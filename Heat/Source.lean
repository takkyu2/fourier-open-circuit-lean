module

public import Heat.EqualTag
public import Heat.TagMix
public import Heat.InitialGibbs
public import Heat.TagLimit

/-! Square integrability and normalization of the physical point source, with arbitrary angular law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs PureHeat.Lattice Classical
variable {X E : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r z : ℝ} {p q : ℝ → Coeff X}

open Band
variable [Fintype X] {T : ℝ} {i j : Port X} {ν : Measure (Heights b)}

def U (b : Moves X d) (t : ℝ) (i : Port X) (z : Sample b) := observing b z.1.1 0 t i z.2
def P (T : ℝ) (b : Moves X d) (i : Port X) (z : Sample b) := pulseTag T b z.1.1 i z.2

theorem U_meas (hd : dimensions d) (b : Moves X d) (t : ℝ) (i : Port X) : Measurable (U b t i) :=
  component_env hd b _ _ _

theorem raw_ms (hd : dimensions d) (ha : short b a) (hT : 0 < T) (u t : ℝ) (i : Port X) :
    ms (thermal X d T) (fun z => value i (mesh b a u t z)) = 2*T^2 :=
  (ms_push ((ha.spacing hd).mp hT u t) (value_meas i)).trans (port_ms (fun _ => hT) i.1 i.2)

theorem observed_ms (hd : dimensions d) (ha : short b a) (hT : 0 < T) (u t : ℝ) (i : Port X) :
    ms (thermal X d T) (observing b a u t i) ≤ 8*T^2 := by
  rw [funext (observed hd ha u t i)]
  refine (ms_add_bound ((raw_lp hd ha hT u (t-eps) i).const_mul _)
    ((raw_lp hd ha hT u (t+eps) i).const_mul _)).trans ?_
  rw [ms_const_mul,ms_const_mul,raw_ms hd ha hT,raw_ms hd ha hT]
  have r := fraction_range hd ha t i
  have k : (1-fraction b a t i)^2+(fraction b a t i)^2 ≤ 2 := by nlinarith [r.1,r.2]
  linarith [mul_le_mul_of_nonneg_right k (sq_nonneg T)]

omit [Fintype X] in
theorem prod_lp {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ρ : Measure A} [IsProbabilityMeasure ρ]
    {f : A × Ω → ℝ} {M : ℝ} (hf : Measurable f) (l : ∀ a, MemLp (Gibbs.slice f a) 2 μ)
    (k : ∀ a, ms μ (Gibbs.slice f a) ≤ M) : MemLp f 2 (ρ.prod μ) := by
  have m : Measurable (fun z => f z^2) := by fun_prop
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable,
    integrable_prod_iff m.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun a => (l a).integrable_sq,?_⟩
  simp only [Real.norm_eq_abs,show ∀ v : ℝ, |v^2| = v^2 from fun v => abs_of_nonneg (sq_nonneg v)]
  refine (integrable_const M).mono
    m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun z => sq_nonneg _))]
  exact (k a).trans (le_abs_self _)

variable [IsProbabilityMeasure ν]

theorem U_lp (hd : dimensions d) (b : Moves X d) (hT : 0 < T) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] (t : ℝ) (i : Port X) :
    MemLp (U b t i) 2 (productLaw T b ν) := by
  have := prob_eq X (Links X d) hT
  exact prod_lp (U_meas hd b t i) (fun a => observed_lp hd a.2 hT 0 t i)
    (fun a => observed_ms hd a.2 hT 0 t i)

theorem P_lp (hd : dimensions d) (b : Moves X d) (hT : 0 < T) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] (i : Port X) :
    MemLp (P T b i) 2 (productLaw T b ν) := by
  have := prob_eq X (Links X d) hT
  have : IsProbabilityMeasure (productLaw T b ν) := by unfold productLaw;infer_instance
  exact ((U_lp hd b hT ν 0 i).sub (memLp_const T)).const_mul _

theorem U_mean (hd : dimensions d) (b : Moves X d) (hT : 0 < T) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] (t : ℝ) (i : Port X) :
    avg (productLaw T b ν) (U b t i) = T := by
  have := prob_eq X (Links X d) hT
  have : IsProbabilityMeasure (productLaw T b ν) := by unfold productLaw;infer_instance
  have q := int_of_lp (U_lp hd b hT ν t i)
  rw [avg,productLaw,integral_prod _ q]
  have k (a : Heights b) : (∫ z, U b t i (a,z) ∂thermal X d T) = T :=
    observed_mean hd a.2 hT _ _ _
  simp only [show ∀ a : Heights b, (∫ z, U b t i (a,z) ∂eqLaw X (Links X d) T) = T from k]
  simp


omit [Fintype X] in
theorem whole (b : Moves X d) (i : X) (t : ℝ) :
    Lattice.energy b i t = fun z => U b t (false,i) z + U b t (true,i) z := rfl

theorem whole_lp (hd : dimensions d) (b : Moves X d) (hT : 0 < T) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] (i : X) (t : ℝ) :
    MemLp (Lattice.energy b i t) 2 (productLaw T b ν) :=
  (U_lp hd b hT ν t (false,i)).add (U_lp hd b hT ν t (true,i))

theorem whole_avg (hd : dimensions d) (b : Moves X d) (hT : 0 < T) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] (i : X) (t : ℝ) :
    avg (productLaw T b ν) (Lattice.energy b i t) = 2*T := by
  have := prob_eq X (Links X d) hT
  have : IsProbabilityMeasure (productLaw T b ν) := by unfold productLaw;infer_instance
  rw [whole,avg_add (U_lp hd b hT ν _ _) (U_lp hd b hT ν _ _),U_mean hd _ hT,U_mean hd _ hT,two_mul]

theorem crossed (hd : dimensions d) (b : Moves X d) (hT : 0 < T) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] (t : ℝ) (i j : Port X) :
    Integrable (fun a : Heights b => response T b a.1 t i j) ν ∧
      cov (productLaw T b ν) (P T b i) (U b t j) =
        ∫ a : Heights b, response T b a.1 t i j ∂ν := by
  have := prob_eq X (Links X d) hT
  have k := (P_lp hd b hT ν i).integrable_mul (U_lp hd b hT ν t j)
  unfold productLaw at k
  exact ⟨k.integral_prod_left,integral_prod _ k⟩

theorem side_cc (hd : dimensions d) (b : Moves X d) (hT : 0 < T) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] (t : ℝ) (i j : X) :
    (1/T^2)*cc (productLaw T b ν) (Lattice.energy b i 0) (Lattice.energy b j t) =
      ∑ s, ∑ r, cov (productLaw T b ν) (P T b (s,i)) (U b t (r,j)) := by
  have := prob_eq X (Links X d) hT
  have : IsProbabilityMeasure (productLaw T b ν) := by unfold productLaw;infer_instance
  have z := whole_lp hd b hT ν i 0
  have y := whole_lp hd b hT ν j t
  have e : (fun x => (1/T^2) * Stats.center (productLaw T b ν) (Lattice.energy b i 0) x) =
      fun x => P T b (false,i) x + P T b (true,i) x := by
    ext x
    rw [Stats.center,whole_avg hd b hT,whole]
    unfold P pulseTag U
    ring
  have g : cc (productLaw T b ν) (Lattice.energy b i 0) (Lattice.energy b j t) =
      cov (productLaw T b ν) (Stats.center (productLaw T b ν) (Lattice.energy b i 0))
        (Lattice.energy b j t) := by
    rw [cc_eq z y]
    unfold Stats.center
    rw [cov_sub_left z (memLp_const _) y]
    simp only [cov,integral_const_mul,avg]
  rw [g,← cov_mul_left,e,cov_add_left (P_lp hd b hT ν _) (P_lp hd b hT ν _) y,whole,
    cov_add_right (P_lp hd b hT ν _) (U_lp hd b hT ν _ _) (U_lp hd b hT ν _ _),
    cov_add_right (P_lp hd b hT ν _) (U_lp hd b hT ν _ _) (U_lp hd b hT ν _ _)]
  simp only [Fintype.sum_bool]
  ring

end PureHeat.Response
