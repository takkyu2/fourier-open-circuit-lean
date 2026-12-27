module

public import Heat.CompactLaw

/-! A continuous probability kernel up to a fixed positive normalization. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open Classical
variable {I E : Type} [Fintype I] [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {f : E → I → ℝ} {δ ε : ℝ} {μ : ProbabilityMeasure E}
  {F : (I → ℝ) → ℝ}

def hood (δ : ℝ) (z : I → ℝ) := max 0 (δ-‖z‖)

theorem hood_cont (δ : ℝ) : Continuous (hood δ (I:=I)) := by
  unfold hood
  fun_prop

theorem hood_nn (δ : ℝ) (z : I → ℝ) : 0 ≤ hood δ z := le_max_left ..

theorem hood_support (z : I → ℝ) (k : hood δ z ≠ 0) : ‖z‖ < δ :=
  lt_of_not_ge fun e => k (max_eq_left (sub_nonpos.mpr e))

theorem hood_compact (δ : ℝ) : HasCompactSupport (hood δ (I:=I)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ) fun y hy => ?_
  exact Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (hood_support y hy).le)

def weight (I : Type) [Fintype I] (δ : ℝ) := ∫ z : I → ℝ, hood δ z

theorem weight_pos (I : Type) [Fintype I] (h : 0 < δ) : 0 < weight I δ := by
  exact (hood_cont δ).integral_pos_of_hasCompactSupport_nonneg_ne_zero (hood_compact δ)
    (hood_nn δ) (x:=0) (by simp [hood,h,ne_of_gt])

def blurred (f : E → I → ℝ) (μ : ProbabilityMeasure E) (δ : ℝ) (y : I → ℝ) :=
  ∫ x, hood δ (f x-y) ∂(μ : Measure E)

theorem translated_int (μ : ProbabilityMeasure E) (c : Continuous f) (δ : ℝ) :
    Integrable (fun z : E × (I → ℝ) => hood δ (f z.1-z.2)) ((μ : Measure E).prod volume) := by
  have m : Continuous (fun z : E × (I → ℝ) => hood δ (f z.1-z.2)) :=
    (hood_cont δ).comp ((c.comp continuous_fst).sub continuous_snd)
  have u : Integrable (hood δ (I:=I)) :=
    (hood_cont δ).integrable_of_hasCompactSupport (hood_compact δ)
  rw [integrable_prod_iff m.aestronglyMeasurable]
  constructor
  · apply ae_of_all
    intro x
    have p : MeasurePreserving (fun y => f x-y) volume volume := by
      simp_rw [sub_eq_add_neg]
      exact (measurePreserving_add_left volume (f x)).comp (Measure.measurePreserving_neg volume)
    exact (p.integrable_comp u.1).mpr u
  · simp only [Real.norm_eq_abs,abs_of_nonneg (hood_nn _ _)]
    have e (x : E) : (∫ y, hood δ (f x - y)) = weight I δ :=
      integral_sub_left_eq_self (hood δ) volume (f x)
    simp_rw [e]
    exact integrable_const _

end PureHeat.PL
