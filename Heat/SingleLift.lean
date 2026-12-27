module

public import Heat.ProductLoss

/-! Changing a single height costs only incoming and outgoing bonds. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d}

theorem shift_loss [Fintype X] [DecidableEq X] (hr : 0 < r)
    (q : ∀ x y : ℝ, |x-y| < δ → edge x ≤ edge y + edge x * lossAt r x)
    (ht : |t| < δ) (b : Moves X d) (i : X) (x : X → ℝ) :
    gradientWeight b x ≤ gradientWeight b (x + Pi.single i t) +
      gradientWeight b x * siteLoss r b i x := by
  let a (k : X) (j : Fin d) := lossAt r (gap k (b j k) x)
  let f (k : X) (j : Fin d) := (if k = i then a k j else 0) +
    (if k = (b j).symm i then a k j else 0)
  have nf (k j) : 0 ≤ f k j :=
    add_nonneg (ite_nonneg (loss_nn hr _) le_rfl) (ite_nonneg (loss_nn hr _) le_rfl)
  have sum : siteLoss r b i x = ∑ k, ∑ j, f k j := by
    rw [sum_comm]
    simp [f,sum_add_distrib,a,siteLoss]
  rw [sum]
  apply product_loss _ _ _ _ (fun _ => prod_nonneg fun _ _ => edge_nn _)
    (fun _ => prod_nonneg fun _ _ => edge_nn _) (fun _ => sum_nonneg fun _ _ => nf ..)
  intro k
  apply product_loss _ _ _ _ (fun _ => edge_nn _) (fun _ => edge_nn _) (nf k)
  intro j
  by_cases p : k = i ∨ k = (b j).symm i
  · have e : a k j ≤ f k j := by
      unfold f
      rcases p with p|p
      · rw [ite_eq_left p]
        exact le_add_of_nonneg_right (ite_nonneg (loss_nn hr _) le_rfl)
      · rw [ite_eq_left p]
        exact le_add_of_nonneg_left (ite_nonneg (loss_nn hr _) le_rfl)
    refine le_trans (q _ _ ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left e (edge_nn _)))
    simp only [gap,Pi.add_apply,Pi.single_apply]
    split_ifs <;> ring_nf
    all_goals try simp only [abs_zero,abs_neg]
    all_goals linarith [abs_nonneg t]
  · have e : b j k ≠ i := fun h => p (.inr ((b j).eq_symm_apply.mpr h))
    simp only [gap,Pi.add_apply,Pi.single_apply,ite_eq_right (not_or.mp p).1,ite_eq_right e,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (edge_nn _) (nf k j))

end PureHeat.PL
