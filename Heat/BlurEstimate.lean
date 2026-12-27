module

public import Heat.TranslateTest

/-! The same error bound applies after averaging small shifts. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open Classical
variable {I E : Type} [Fintype I] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {f : E → I → ℝ} {δ ε : ℝ} {μ : ProbabilityMeasure E}
  {F : (I → ℝ) → ℝ}

def SmallShifts (f : E → I → ℝ) (μ : ProbabilityMeasure E) (δ ε : ℝ) :=
  ∀ y : I → ℝ, ‖y‖ < δ → ∀ F : (I → ℝ) → ℝ, Continuous F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
    |(∫ x, F (f x) ∂(μ : Measure E)) - ∫ x, F (f x - y) ∂(μ : Measure E)| ≤ ε

theorem blur_error (p : SmallShifts f μ δ ε) (c : Continuous f)
    (m : Continuous F) (k : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    |weight I δ * (∫ x, F (f x) ∂(μ : Measure E)) -
      ∫ y, blurred f μ δ y * F y| ≤ weight I δ * ε := by
  have u : Integrable (hood δ (I:=I)) :=
    (hood_cont δ).integrable_of_hasCompactSupport (hood_compact δ)
  have v := (shift_product μ c δ m k).integral_prod_right
  simp_rw [integral_const_mul] at v
  rw [blur_formula μ c δ m k,weight,← integral_mul_const,← integral_mul_const,← integral_sub
    (u.mul_const _) v,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (u.mul_const ε) (ae_of_all _ fun y => ?_)
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hood_nn _ _)]
  rcases eq_or_ne (hood δ y) 0 with e|e
  · rw [e,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (p y (hood_support y e) F m k) (hood_nn _ _)

end PureHeat.PL
