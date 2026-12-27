module

public import Heat.WeightShift
public import Heat.RootLoss

/-! Uniform average cost for perturbing any one unpinned height. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d}

theorem single_estimate (hr : 0 < r)
    (q : ∀ x y : ℝ, |x-y| < δ → edge x ≤ edge y + edge x * lossAt r x)
    (ht : |t| < δ) (i : SitesOf l) (hi : i ≠ 0) {f : (SitesOf l → ℝ) → ℝ}
    (p : Continuous f) (k : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    let w := regularized (geometry l) 0
    mean w f ≤ mean w (fun x => f (x-Pi.single i t)) + budget r (periodLaw l) := by
  rw [← loss_mean hr l i]
  refine move_estimate (regularized_law l.L 0) _ p (loss_continuous hr i) k
    (fun x => sum_nonneg fun _ _ => add_nonneg (loss_nn hr _) (loss_nn hr _)) ?_
  intro x
  have u := mul_le_mul_of_nonneg_left (shift_loss hr q ht (geometry l) i x) (tent_nn 1 (x 0))
  simp only [reg_eq,Pi.add_apply,Pi.single_eq_of_ne hi.symm,add_zero,mul_add,← mul_assoc] at u ⊢
  exact u

theorem single_diff (hr : 0 < r)
    (q : ∀ x y : ℝ, |x-y| < δ → edge x ≤ edge y + edge x * lossAt r x)
    (ht : |t| < δ) (i : SitesOf l) (hi : i ≠ 0) {f : (SitesOf l → ℝ) → ℝ}
    (p : Continuous f) (k : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    let w := regularized (geometry l) 0
    |mean w f - mean w (fun x => f (x-Pi.single i t))| ≤ budget r (periodLaw l) := by
  have a := single_estimate hr q ht i hi p k
  have h : |-t| < δ := by rwa [abs_neg]
  have e := single_estimate (f:=fun x => f (x-Pi.single i t)) hr q h i hi
    (by fun_prop) (fun _ => k _)
  simp only [Pi.single_neg,sub_neg_eq_add,add_sub_cancel_right] at e
  dsimp only at a ⊢
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end PureHeat.PL
