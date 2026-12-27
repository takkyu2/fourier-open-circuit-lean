module

public import Heat.Darboux

/-! Period three or more separates the incoming and outgoing neighbors. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

theorem distinct (i : SitesOf l) (j : Fin d) : geometry l j i ≠ i := by
  have a : Fact (1 < l.L j) := ⟨by have := l.large j; omega⟩
  intro k
  have p := congrFun k j
  simp [geometry,periodic,Pi.add_apply] at p

theorem axis_injective (i : SitesOf l) :
    Function.Injective (fun j => geometry l j i) := by
  intro j k h
  have a : Fact (1 < l.L j) := ⟨by have := l.large j; omega⟩
  by_contra s
  have p := congrFun h j
  simp [geometry,periodic,Pi.single_eq_of_ne s] at p

theorem no_return (i : SitesOf l) (j k : Fin d) :
    geometry l k (geometry l j i) ≠ i := by
  have g := l.large j
  have a : Fact (1 < l.L j) := ⟨by omega⟩
  intro h
  have p := congrFun h j
  by_cases s : j = k
  · subst k
    have f : (1:ZMod (l.L j)) + 1 = 0 := by
      simpa [geometry,periodic,add_assoc] using p
    have m : ((2:ℕ):ZMod (l.L j)) = 0 := by simpa [one_add_one_eq_two] using f
    have v := congrArg ZMod.val m
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at v
    contradiction
  simp [geometry,periodic,Pi.single_eq_of_ne s] at p

end PureHeat.Mechanics
