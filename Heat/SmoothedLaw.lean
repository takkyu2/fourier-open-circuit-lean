module

public import Heat.Smoothing
public import Heat.EqualMass

/-! Weak convergence on a compact space gives uniform convergence after smoothing. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open Classical
variable {I E : Type} [Fintype I] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {f : E → I → ℝ} {δ ε : ℝ} {μ : ProbabilityMeasure E}
  {F : (I → ℝ) → ℝ}

theorem blurred_int (μ : ProbabilityMeasure E) (c : Continuous f) (δ : ℝ) :
    Integrable (blurred f μ δ) :=
  (translated_int μ c δ).integral_prod_right

theorem blurred_mass (μ : ProbabilityMeasure E) (c : Continuous f) (δ : ℝ) :
    (∫ y, blurred f μ δ y) = weight I δ := by
  unfold blurred
  rw [← integral_integral_swap (f:=fun x y => hood δ (f x-y)) (translated_int μ c δ)]
  simp_rw [integral_sub_left_eq_self (hood δ) volume]
  simp [weight]

variable [CompactSpace E]

theorem blurred_L1 {A : Type} {g : Filter A} [g.IsCountablyGenerated]
    {μs : A → ProbabilityMeasure E} (p : Tendsto μs g (𝓝 μ)) (c : Continuous f) (δ : ℝ) :
    Tendsto (fun i => ∫ y, |blurred f (μs i) δ y - blurred f μ δ y|) g (𝓝 0) := by
  apply L1_from_mass (blurred_int μ c δ) (fun y => integral_nonneg fun _ => hood_nn ..)
    (fun i => blurred_int (μs i) c δ) (fun _ _ => integral_nonneg fun _ => hood_nn ..)
    (fun i => (blurred_mass _ c δ).trans (blurred_mass _ c δ).symm)
  intro y
  exact bounded_test p _ ((hood_cont δ).comp (c.sub continuous_const))

theorem blur_uniform {A : Type} {g : Filter A} [g.IsCountablyGenerated]
    {μs : A → ProbabilityMeasure E} (p : Tendsto μs g (𝓝 μ)) (c : Continuous f) (δ : ℝ)
    (e : 0 < ε) :
    ∀ᶠ i in g, ∀ F : (I → ℝ) → ℝ, Continuous F → (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      |(∫ y, blurred f (μs i) δ y * F y) - ∫ y, blurred f μ δ y * F y| ≤ ε := by
  filter_upwards [(blurred_L1 p c δ).eventually (gt_mem_nhds e)] with i b F m k
  have v : ∀ᵐ y ∂volume, ‖F y‖ ≤ 1 :=
    ae_of_all _ fun y => (Real.norm_of_nonneg (k y).1).trans_le (k y).2
  have r (ν : ProbabilityMeasure E) := (blurred_int ν c δ).mul_bdd m.aestronglyMeasurable v
  rw [← integral_sub (r _) (r _),← Real.norm_eq_abs]
  refine le_trans ?_ b.le
  refine norm_integral_le_of_norm_le (show Integrable (fun y => |blurred f (μs i) δ y - blurred f μ δ y|) from
    ((blurred_int (μs i) c δ).sub (blurred_int μ c δ)).abs) ?_
  filter_upwards [v] with y h
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) h

end PureHeat.PL
