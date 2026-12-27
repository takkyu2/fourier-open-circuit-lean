module

public import Heat.FixedField

/-! Equality of pairings in the volume limit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

theorem invisible_zero (T : ℝ) (X : Family d) : Invisible T X (fun _ _ => 0) := by
  simp only [Invisible,innerV,cov,mul_zero,integral_zero,zero_div]
  exact tendsto_const_nhds

theorem Same.refl (T : ℝ) (X Y : Family d) : Same T X Y Y := by
  simp only [Same,sub_self];exact tendsto_const_nhds

theorem Same.symm (h : Same T X Y Z) : Same T X Z Y := by
  unfold Same at *
  simpa only [neg_sub,neg_zero] using h.neg

theorem Same.trans {W : Family d} (h : Same T X Y Z) (g : Same T X Z W) : Same T X Y W := by
  unfold Same at *
  simpa only [sub_add_sub_cancel,add_zero] using h.add g

theorem Same.out (h : Same T X Y Z) (k : Invisible T X Z) : Invisible T X Y := by
  unfold Same at h
  unfold Invisible at *
  simpa only [sub_add_cancel,add_zero] using h.add k

theorem Same.ae (ht : 0 < T) (h : ∀ᶠ l in volumes d, ∀ x, safe x.2 → Y l x = Z l x) :
    Same T X Y Z := by
  refine (tendsto_const_nhds (x:=(0:ℝ))).congr' ?_
  filter_upwards [h] with l e
  have m : cov (equilibrium T l) (X l) (Y l) = cov (equilibrium T l) (X l) (Z l) :=
    integral_congr_ae ((box_safe ht l).mono fun x a => congrArg (X l x * ·) (e x a))
  rw [innerV,innerV,m,sub_self]

end PureHeat.Charges
