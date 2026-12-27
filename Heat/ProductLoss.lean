module

public import Heat.EdgeDefect

/-! Multiplicative errors need only be charged at the incident edges. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d}

theorem product_loss {I : Type} (s : Finset I) (p q f : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, p i ≤ q i + p i * f i) :
    ∏ i ∈ s, p i ≤ ∏ i ∈ s, q i + (∏ i ∈ s, p i) * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    have m : 0 ≤ min (p a) (q a) := le_min (hp a) (hq a)
    have n : p a ≤ min (p a) (q a) + p a * f a := by
      rcases min_choice (p a) (q a) with e|e
      · rw [e]; exact le_add_of_nonneg_right (mul_nonneg (hp _) (hf _))
      · rw [e]; exact h a
    have u := prod_nonneg (s:=s) (fun i _ => hp i)
    have v := prod_nonneg (s:=s) (fun i _ => hq i)
    have w := sum_nonneg (s:=s) (fun i _ => hf i)
    have k := mul_le_mul_of_nonneg_left ih m
    linarith [mul_le_mul_of_nonneg_right n u,
      mul_le_mul_of_nonneg_right (min_le_right (p a) (q a)) v,
      mul_le_mul_of_nonneg_right (min_le_left (p a) (q a)) (mul_nonneg u w)]

def siteLoss (r : ℝ) (b : Moves X d) (i : X) (x : X → ℝ) :=
  ∑ j, (lossAt r (gap i (b j i) x) + lossAt r (gap ((b j).symm i) i x))

theorem loss_continuous (hr : 0 < r) (i : X) : Continuous (siteLoss r b i) := by
  apply continuous_finsetSum
  intro j _
  exact ((loss_cont hr).comp (by unfold gap;fun_prop)).add
    ((loss_cont hr).comp (by unfold gap;fun_prop))

end PureHeat.PL
