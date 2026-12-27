module

public import Heat.SingleLift

/-! A translated normalized expectation tested on the unit interval. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d}

theorem move_estimate {X : Type} [Fintype X] {w f g : (X → ℝ) → ℝ}
    (h : Law w) (a : X → ℝ) (cf : Continuous f) (cg : Continuous g)
    (u : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (v : ∀ x, 0 ≤ g x)
    (e : ∀ x, w x ≤ w (x+a) + w x*g x) :
    mean w f ≤ mean w (fun x => f (x-a)) + mean w g := by
  rw [mean,mean,mean,← add_div]
  apply div_le_div_of_nonneg_right _ h.pos.le
  have p : Integrable (fun x => w x * f (x-a)) :=
    den_mul h.toDensity (cf.comp (continuous_id.sub continuous_const))
  have q : Integrable (fun x => w (x+a)*f x) := by
    simpa only [Function.comp_def,add_sub_cancel_right] using
      ((measurePreserving_add_right volume a).integrable_comp p.1).mpr p
  have m : (∫ x, w (x+a)*f x) = ∫ x, w x * f (x-a) := by
    simpa only [add_sub_cancel_right] using integral_add_right_eq_self (fun x => w x*f (x-a)) a
  rw [← m,← integral_add q (den_mul h.toDensity cg)]
  apply integral_mono (den_mul h.toDensity cf) (q.add (den_mul h.toDensity cg))
  intro x
  have n := mul_le_mul_of_nonneg_right (e x) (u x).1
  have b := mul_le_of_le_one_right (mul_nonneg (h.nn x) (v x)) (u x).2
  simp only [Pi.add_apply]
  linarith [n,b]

end PureHeat.PL
