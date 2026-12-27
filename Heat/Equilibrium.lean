module

public import Heat.History
public import Heat.MSE

/-! Independent port fluctuations and the scatter variance on an equilibrium section. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Circuit

open Gate Product Classical

theorem expect_push {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {F : Ω → Ξ} (h : MeasurePreserving F μ ν)
    {g : Ξ → ℝ} (hg : Measurable g) : (∫ z, g (F z) ∂μ) = ∫ z, g z ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable,h.map_eq]

theorem cov_push {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {F : Ω → Ξ} (h : MeasurePreserving F μ ν)
    {f g : Ξ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    cov μ (fun z => f (F z)) (fun z => g (F z)) = cov ν f g :=
  expect_push h (hf.mul hg)

variable {X E : Type*} {T : ℝ}

theorem prob_eq (X E : Type*) (ht : 0 < T) : IsProbabilityMeasure (eqLaw X E T) :=
  prob_section _ (fun _ => ht)

def fluct (T : ℝ) (b : Bool) (i : X) (z : Config X E) := port b i z - T

@[fun_prop] theorem meas_port (b : Bool) (i : X) : Measurable (port (E := E) b i) := by
  unfold port; cases b <;> simp <;> fun_prop

@[fun_prop] theorem meas_fluct (T : ℝ) (b : Bool) (i : X) :
    Measurable (fluct (E := E) T b i) := (meas_port b i).sub measurable_const

theorem port_eval {t : X → ℝ} (ht : ∀ i, 0 < t i) (b : Bool) (i : X) :
    MeasurePreserving (port b i) (sectionLaw E t) (law (t i)) := by
  have : ∀ i, IsProbabilityMeasure (law (t i)) := fun i => prob (ht i)
  have e := measurePreserving_eval_infinitePi (fun i => law (t i)) i
  cases b
  · exact (e.comp measurePreserving_fst).comp measurePreserving_fst
  · exact (e.comp measurePreserving_snd).comp measurePreserving_fst

theorem two_ports {t : X → ℝ} (ht : ∀ i, 0 < t i) {b c : Bool} {i j : X}
    (hne : (b,i) ≠ (c,j)) :
    MeasurePreserving (fun z => (port b i z,port c j z)) (sectionLaw E t)
      ((law (t i)).prod (law (t j))) := by
  have : ∀ i, IsProbabilityMeasure (law (t i)) := fun i => prob (ht i)
  have e (h : i ≠ j) : MeasurePreserving (fun u => (u i,u j))
      (Measure.infinitePi (fun k => law (t k))) ((law (t i)).prod (law (t j))) :=
    ⟨by fun_prop,Measure.infinitePi_map_eval_prod h⟩
  cases b <;> cases c
  · exact ((e (by simpa using hne)).comp measurePreserving_fst).comp measurePreserving_fst
  · exact (mom_eval ht i j).comp measurePreserving_fst
  · exact ((Measure.measurePreserving_swap).comp (mom_eval ht j i)).comp measurePreserving_fst
  · exact ((e (by simpa using hne)).comp measurePreserving_snd).comp measurePreserving_fst

theorem port_L2 {t : X → ℝ} (ht : ∀ i, 0 < t i) (b : Bool) (i : X) :
    MemLp (port b i) 2 (sectionLaw E t) := by
  have h : MemLp (fun x => x) 2 (law (t i)) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (law_int (ht i) 2)
  exact h.comp_measurePreserving (port_eval ht b i)

theorem port_mean {t : X → ℝ} (ht : ∀ i, 0 < t i) (b : Bool) (i : X) :
    (∫ z, port b i z ∂sectionLaw E t) = t i :=
  (expect_push (port_eval ht b i) measurable_id).trans (law_one (ht i))

theorem port_ms {t : X → ℝ} (ht : ∀ i, 0 < t i) (b : Bool) (i : X) :
    ms (sectionLaw E t) (port b i) = 2 * t i ^ 2 :=
  (ms_push (port_eval ht b i) measurable_id).trans (law_two (ht i))

theorem fluct_L2 (ht : 0 < T) (b : Bool) (i : X) : MemLp (fluct T b i) 2 (eqLaw X E T) := by
  have := prob_eq X E ht
  exact (port_L2 (t := fun _ => T) (fun _ => ht) b i).sub (memLp_const T)

theorem fluct_mean (ht : 0 < T) (b : Bool) (i : X) :
    (∫ z, fluct T b i z ∂eqLaw X E T) = 0 := by
  have := prob_eq X E ht
  unfold fluct
  rw [integral_sub ((port_L2 (t := fun _ => T) (fun _ => ht) b i).integrable (by norm_num))
    (integrable_const _),port_mean (fun _ => ht)]
  simp

theorem fluct_ms (ht : 0 < T) (b : Bool) (i : X) :
    ms (eqLaw X E T) (fluct T b i) = T^2 := by
  have := prob_eq X E ht
  unfold fluct
  rw [ms_sub (port_L2 (t := fun _ => T) (fun _ => ht) b i) (memLp_const _),
    port_ms (fun _ => ht)]
  simp [ms,cov,integral_mul_const,port_mean (t := fun _ => T) (fun _ => ht)]
  ring

theorem port_cross (ht : 0 < T) {b c : Bool} {i j : X} (hn : (b,i) ≠ (c,j)) :
    cov (eqLaw X E T) (port b i) (port c j) = T^2 := by
  have := prob ht
  refine (expect_push (two_ports (t := fun _ => T) (fun _ => ht) hn)
    (g := fun q => q.1 * q.2) (measurable_fst.mul measurable_snd)).trans ?_
  rw [integral_prod_mul (fun x => x) (fun x => x),law_one ht,sq]

theorem fluct_cross (ht : 0 < T) {b c : Bool} {i j : X} (hn : (b,i) ≠ (c,j)) :
    cov (eqLaw X E T) (fluct T b i) (fluct T c j) = 0 := by
  have := prob ht
  have e : (∫ x, x - T ∂law T) = 0 := by
    rw [integral_sub (by simpa using law_int ht 1) (integrable_const _),law_one ht]
    simp
  refine (expect_push (two_ports (t := fun _ => T) (fun _ => ht) hn)
    ((measurable_fst.sub measurable_const).mul (measurable_snd.sub measurable_const))
    (g := fun x => (x.1 - T) * (x.2 - T))).trans ?_
  rw [integral_prod_mul (fun x => x-T) (fun x => x-T),e,zero_mul]

variable (w : Wiring X E) (e : E)

theorem pulse_preserving (ht : 0 < T) :
    MeasurePreserving (pulse w e) (eqLaw X E T) (eqLaw X E T) :=
  single_preserving w e ht (gibbs_preserving ht)

theorem output_L2 (ht : 0 < T) : MemLp (fun z => (output w e z).1) 2 (eqLaw X E T) := by
  have f : (fun z => port false (w.src e) (pulse w e z)) = fun z => (output w e z).1 := by
    ext z
    simp [port,pulse_mom,install]
  rw [← f]
  exact (port_L2 (t := fun _ => T) (fun _ => ht) false _).comp_measurePreserving
    (pulse_preserving w e ht)

theorem noise_L2 (ht : 0 < T) : MemLp (noise w e) 2 (eqLaw X E T) := by
  have p := port_L2 (E := E) (t := fun _ : X => T) (fun _ => ht)
  unfold noise
  simp only [div_eq_mul_inv,← mul_comm (2:ℝ)⁻¹]
  exact (output_L2 w e ht).sub (((p false (w.src e)).add (p true (w.dst e))).const_mul _)

theorem transfer_L2 (ht : 0 < T) : MemLp (transfer w e) 2 (eqLaw X E T) :=
  (port_L2 (t := fun _ => T) (fun _ => ht) false (w.src e)).sub (output_L2 w e ht)

theorem transfer_mean (ht : 0 < T) : (∫ z, transfer w e z ∂eqLaw X E T) = 0 := by
  have := prob_eq X E ht
  have f : (fun z => (output w e z).1) = (fun z => port false (w.src e) (pulse w e z)) := by
    ext z; simp [port,pulse_mom,install]
  change (∫ z, port false (w.src e) z - (output w e z).1 ∂eqLaw X E T) = 0
  rw [integral_sub ((port_L2 (t := fun _ => T) (fun _ => ht) false (w.src e)).integrable (by norm_num))
    ((output_L2 w e ht).integrable (by norm_num)),f,expect_push (pulse_preserving w e ht) (meas_port _ _),
    sub_self]

variable [Countable X] [Countable E]

theorem noise_ms (ht : 0 < T) : ms (eqLaw X E T) (noise w e) = T^2 / 2 := by
  have := prob_eq X E ht
  have h := start_section (E := E) (T := fun _ : X => T) (fun _ => ht)
    (f := fun _ => (0:ℝ)) measurable_const
  have p := port_L2 (E := E) (t := fun _ : X => T) (fun _ => ht)
  refine (h.noise_square w e (noise_L2 w e ht).integrable_sq).trans ?_
  rw [integral_div]
  change ms (eqLaw X E T) (fun z => port false (w.src e) z + port true (w.dst e) z) / 12 = _
  rw [ms_add (p _ _) (p _ _),port_ms (fun _ => ht),port_ms (fun _ => ht),
    port_cross ht (by simp)]
  ring

theorem transfer_ms (ht : 0 < T) : ms (eqLaw X E T) (transfer w e) = T^2 := by
  have := prob_eq X E ht
  have h := start_section (E := E) (T := fun _ : X => T) (fun _ => ht)
    (f := fun _ => (0:ℝ)) measurable_const
  have p := port_L2 (E := E) (t := fun _ : X => T) (fun _ => ht)
  let u := fun z : Config X E => port false (w.src e) z - port true (w.dst e) z
  have hu : MemLp u 2 (eqLaw X E T) := (p false _).sub (p true _)
  have o : cov (eqLaw X E T) u (noise w e) = 0 := h.orth w e
    (fun x => x.1.1 (w.src e) - x.1.2 (w.dst e)) (by fun_prop)
    (hu.integrable_mul (noise_L2 w e ht))
  have a : transfer w e = fun z => (1/2:ℝ) * u z - noise w e z := by
    ext z; simp [u,transfer,noise,pair,port]; ring
  rw [a,ms_sub (hu.const_mul _) (noise_L2 w e ht),noise_ms w e ht,ms_const_mul,cov_mul_left,o]
  unfold u
  rw [ms_sub (p _ _) (p _ _),port_ms (fun _ => ht),port_ms (fun _ => ht),port_cross ht (by simp)]
  ring

section Linear

variable [Fintype X]

/-- Test a centered section by independently chosen coefficients on the two species. -/
def linear (T : ℝ) (u v : X → ℝ) (z : Config X E) : ℝ :=
  (∑ i, u i * fluct T false i z) + ∑ i, v i * fluct T true i z

omit [Countable X] [Countable E] in
@[fun_prop] theorem linear_meas (T : ℝ) (u v : X → ℝ) :
    Measurable (linear (E := E) T u v) := by unfold linear; fun_prop

omit [Countable X] [Countable E] in
theorem linear_L2 (ht : 0 < T) (u v : X → ℝ) :
    MemLp (linear T u v) 2 (eqLaw X E T) :=
  (memLp_finsetSum univ (fun i _ => (fluct_L2 ht false i).const_mul (u i))).add
    (memLp_finsetSum univ (fun i _ => (fluct_L2 ht true i).const_mul (v i)))

omit [Countable X] [Countable E] in
theorem linear_ms (ht : 0 < T) (u v : X → ℝ) :
    ms (eqLaw X E T) (linear T u v) = T^2 * ∑ i, (u i ^2 + v i ^2) := by
  let U := fun b (f : X → ℝ) i z => f i * fluct (E := E) T b i z
  have l (b) (f : X → ℝ) (i : X) (_ : i ∈ (univ : Finset X)) :
      MemLp (U b f i) 2 (eqLaw X E T) := (fluct_L2 ht b i).const_mul _
  have o (b c) (f g : X → ℝ) (i j) (hn : (b,i) ≠ (c,j)) :
      cov (eqLaw X E T) (U b f i) (U c g j) = 0 := by
    unfold U; rw [cov_mul_left,cov_mul_right,fluct_cross ht hn,mul_zero,mul_zero]
  have k (b) (f : X → ℝ) :
      ms (eqLaw X E T) (fun z => ∑ i, U b f i z) = T^2 * ∑ i, f i ^2 := by
    rw [ms_orthogonal univ (l b f) (fun i _ j _ hn => o _ _ _ _ _ _ (by simp [hn])),mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold U; rw [ms_const_mul,fluct_ms ht,mul_comm]
  have r : cov (eqLaw X E T) (fun z => ∑ i, U false u i z) (fun z => ∑ i, U true v i z) = 0 := by
    rw [cov_sum_left univ (l _ _) (memLp_finsetSum univ (l true v))]
    apply sum_eq_zero; intro i hi
    rw [cov_sum_right univ (l _ _ _ hi) (l true v)]
    exact sum_eq_zero fun j _ => o _ _ _ _ _ _ (by simp)
  unfold linear
  rw [ms_add (memLp_finsetSum univ (l false u)) (memLp_finsetSum univ (l true v)),
    k,k,r,sum_add_distrib,mul_add,mul_zero,add_zero]

end Linear

end PureHeat.Circuit
