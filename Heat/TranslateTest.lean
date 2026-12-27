module

public import Heat.Smoothing

/-! Moving the perturbation from a density to a continuous test. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open Classical
variable {I E : Type} [Fintype I] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {f : E → I → ℝ} {δ ε : ℝ} {μ : ProbabilityMeasure E}
  {F : (I → ℝ) → ℝ}

omit [Fintype I] in
theorem unit_norm (k : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (y) : ‖F y‖ ≤ 1 :=
  (Real.norm_of_nonneg (k y).1).trans_le (k y).2

theorem shift_product (μ : ProbabilityMeasure E) (c : Continuous f) (δ : ℝ)
    (m : Continuous F) (k : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun z : E × (I → ℝ) => hood δ z.2 * F (f z.1 - z.2))
      ((μ : Measure E).prod volume) := by
  have p : Integrable (hood δ (I:=I)) := (hood_cont δ (I:=I)).integrable_of_hasCompactSupport (hood_compact δ)
  exact (p.comp_snd (μ : Measure E)).mul_bdd
    (m.comp ((c.comp continuous_fst).sub continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun _ => unit_norm k _)

theorem blur_formula (μ : ProbabilityMeasure E) (c : Continuous f) (δ : ℝ)
    (m : Continuous F) (k : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    (∫ y, blurred f μ δ y * F y) =
       ∫ z, hood δ z * ∫ x, F (f x-z) ∂(μ : Measure E) := by
  have h : Integrable (fun z : E × (I → ℝ) => hood δ (f z.1-z.2) * F z.2)
      ((μ : Measure E).prod volume) :=
    (translated_int μ c δ).mul_bdd (m.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun _ => unit_norm k _)
  unfold blurred
  simp_rw [← integral_mul_const,← integral_const_mul]
  rw [← integral_integral_swap (f:=fun x y => hood δ (f x-y) * F y) h,
    ← integral_integral_swap (f:=fun x z => hood δ z * F (f x-z)) (shift_product μ c δ m k)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun z => hood δ z * F (f x-z)) volume (f x)

end PureHeat.PL
