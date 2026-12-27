module

public import Heat.Agreement

/-! Compact perturbations at fixed scale, with smoothing across a shell of macroscopic width one. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit Band Gibbs Classical
variable {d : ℕ} {T Q : Temperature d} {P : ℝ → Temperature d} {m U R τ D K ε B : ℝ}
  {l : Size d} {x y : Sites d} {c : SitesOf l → ℝ}

def mask (d : ℕ) (R : ℝ) : ContDiffBump (0 : Space d) :=
  ⟨max 1 (R^2),max 1 (R^2)+1,lt_max_of_lt_left zero_lt_one,lt_add_one _⟩

def windowMask (d : ℕ) (R : ℝ) : Temperature d :=
  BoundedContinuousFunction.mkOfBound ⟨_,(mask d R).continuous⟩ 1 (by
    intro x y
    change dist (mask d R x) (mask d R y) ≤ _
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(mask d R).nonneg' x,(mask d R).nonneg' y,
      (mask d R).le_one (x:=x),(mask d R).le_one (x:=y)])

def cutoff (T : Temperature d) (b R : ℝ) : Temperature d :=
  let c := BoundedContinuousFunction.const (Space d) b
  c + windowMask d R * (T-c)

theorem cutoff_eq (T : Temperature d) (b R : ℝ) (x : Space d) :
    cutoff T b R x = b + mask d R x * (T x - b) := rfl

theorem cutoff_limits (g : Range T m U) {b : ℝ} (h : b ∈ Set.Icc m U)
    (R : ℝ) : Range (cutoff T b R) m U := by
  have w (x) : cutoff T b R x ∈ Set.Icc m U := by
    rw [cutoff_eq,show b + mask d R x * (T x - b) =
        (1-mask d R x) • b + mask d R x • T x by simp only [smul_eq_mul];ring]
    exact convex_Icc _ _ h ⟨g.low x,g.high x⟩
      (sub_nonneg.mpr (mask d R).le_one) (mask d R).nonneg (by ring)
  exact ⟨g.positive,g.ordered,fun x => (w x).1,fun x => (w x).2⟩

theorem cutoff_match (g : Range T m U) {b : ℝ} (h : b ∈ Set.Icc m U) :
    LocalMatch T (cutoff T b) m U := by
  refine ⟨cutoff_limits g h,fun R _ x hx => ?_⟩
  have a : x ∈ Metric.closedBall (0:Space d) (mask d R).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right];exact le_max_of_le_right hx
  rw [cutoff_eq,(mask d R).one_of_mem_closedBall a];ring


theorem cutoff_compact (T : Temperature d) (b R : ℝ) :
    HasCompactSupport (fun x => cutoff T b R x-b) := by
  simp_rw [cutoff_eq,add_sub_cancel_left]
  exact (mask d R).hasCompactSupport.mul_right (f':=fun x => T x-b)

theorem cutoff_smooth (T : Temperature d) (b : ℝ) (h : 1 ≤ R) :
    ∃ f : Space d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x,
      f x ∈ Set.Icc (0:ℝ) 1 ∧ (‖x‖ ≤ R^2 → f x = 1) ∧ (R^2+1 ≤ ‖x‖ → f x = 0) ∧
      cutoff T b R x = b + f x * (T x-b) := by
  have p : max 1 (R^2) = R^2 := max_eq_right (by nlinarith)
  refine ⟨mask d R,(mask d R).contDiff,fun x => ⟨⟨(mask d R).nonneg,(mask d R).le_one⟩,
    fun hx => (mask d R).one_of_mem_closedBall ?_,fun hx => (mask d R).zero_of_le_dist ?_,rfl⟩⟩
  · rw [Metric.mem_closedBall,dist_zero_right];exact le_max_of_le_right hx
  · simpa only [mask,p,dist_zero_right] using hx

end PureHeat.Lattice
