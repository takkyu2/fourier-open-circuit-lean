module

public import Heat.Adjoint

/-! Realizing arbitrary signed scalar data by equilibrium correlations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs PureHeat.Lattice Classical
variable {X E : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r z : ℝ} {p q : ℝ → Coeff X}

variable [Fintype X] [Fintype E] {T : ℝ}

def tag (T : ℝ) (i : Port X) (s : Config X E) := (1/T^2)*(value i s - T)
def probe (T : ℝ) (c : Coeff X) (s : Config X E) := ∑ i, c i * tag T i s

omit [Fintype X] [Fintype E] in
theorem tag_lp (ht : 0 < T) (i : Port X) : MemLp (tag T i) 2 (eqLaw X E T) :=
  (fluct_L2 ht i.1 i.2).const_mul _

omit [Fintype X] [Fintype E] in
theorem tag_avg (ht : 0 < T) (i : Port X) : avg (eqLaw X E T) (tag T i) = 0 := by
  unfold tag
  rw [avg_scale]
  change _ * (∫ z, fluct T i.1 i.2 z ∂eqLaw X E T) = _
  rw [fluct_mean ht,mul_zero]

omit [Fintype X] [Fintype E] in
theorem tag_cov (ht : 0 < T) (i j : Port X) :
    cov (eqLaw X E T) (tag T i) (value j) = atom i j := by
  have := prob_eq X E ht
  have m : cov (eqLaw X E T) (fun _ => T) (value j) = T^2 := by
    unfold cov
    rw [integral_const_mul]
    exact (congrArg (T*·) (port_mean (t:=fun _ => T) (E:=E) (fun _ => ht) j.1 j.2)).trans
      (sq T).symm
  have h (i : Port X) : MemLp (value i) 2 (eqLaw X E T) := port_L2 (fun _ => ht) i.1 i.2
  unfold tag atom
  rw [cov_mul_left,cov_sub_left (h i) (memLp_const _) (h j),m]
  by_cases k : j = i
  · subst j
    rw [cov_self,show ms (eqLaw X E T) (value i) = 2*T^2 from port_ms (fun _ => ht) i.1 i.2,
      ite_eq_left rfl]
    field_simp;ring
  · rw [show cov (eqLaw X E T) (value i) (value j) = T^2 from port_cross ht
        (b:=i.1) (c:=j.1) (i:=i.2) (j:=j.2) (Ne.symm k),sub_self,mul_zero,ite_eq_right k]

theorem stage_tag (ht : 0 < T) (i : Port X) :
    Stage (eqLaw X E T) id (tag T i) := by
  refine ⟨start_section (T:=fun _ => T) (fun _ => ht)
    (f:=fun p => (1/T^2)*(pick p i - T)) (by fun_prop),tag_lp ht i,fun j => ?_⟩
  exact port_L2 (fun _ => ht) j.1 j.2

theorem stage_probe (ht : 0 < T) (c : Coeff X) :
    Stage (eqLaw X E T) id (probe T c) := by
  refine ⟨start_section (T:=fun _ => T) (fun _ => ht)
    (f:=fun p => ∑ i, c i * ((1/T^2)*(pick p i - T))) (by fun_prop),
    memLp_finsetSum univ (fun i _ => (tag_lp ht i).const_mul (c i)),fun j => ?_⟩
  exact port_L2 (fun _ => ht) j.1 j.2

omit [Fintype E] in
theorem probe_read (ht : 0 < T) (c : Coeff X) :
    readout (eqLaw X E T) id (probe T c) = c := by
  have := prob_eq X E ht
  ext j
  change cov (eqLaw X E T) (fun z => ∑ i, c i * tag T i z) (value j) = _
  have l : MemLp (value j) 2 (eqLaw X E T) := port_L2 (fun _ => ht) j.1 j.2
  rw [cov_sum_left univ (fun i _ => (tag_lp ht i).const_mul (c i)) l]
  simp [cov_mul_left,tag_cov ht,atom]

theorem evolution (hd : dimensions d) (ha : short b a) (t : ℝ) (c : Coeff X) :
    ∃ p, Solves b a t p ∧ p t = c := by
  have k := ha.spacing hd
  have h : (0:ℝ) < 1 := by norm_num
  have := prob_eq X (Links X d) h
  refine ⟨_,(stage_probe h c).evolves k t,?_⟩
  rw [trace_initial _ k,probe_read h]

end PureHeat.Response
