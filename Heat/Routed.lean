module

public import Heat.BondAxis
public import Heat.Scan

/-! Signed energy sensitivity between different cells. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

def routed (w : ℝ) (i j : SitesOf l) (x : Frame l) :=
  ∑ k, if geometry l k i = j then scan w g (i,k,true) x else 0

theorem routed_next (w : ℝ) (i : SitesOf l) (j : Fin d) (x : Frame l) :
    routed w i (geometry l j i) x = scan w g (i,j,true) x := by
  simp [routed,(axis_injective i).eq_iff]

theorem routed_reverse (w : ℝ) (i : SitesOf l) (j : Fin d) (x : Frame l) :
    routed w (geometry l j i) i x = 0 := by simp [routed,no_return]

theorem source_select (o : Bool) (h : i ≠ j) (w : ℝ) (x : Frame l) :
    sumAt (geometry l) (fun e => scan w g e x * (if e.1 = i then 1 else 0)) o j =
      if o then routed w i j x else 0 := by
  unfold sumAt
  rw [Fintype.sum_prod_type]
  cases o
  · simp [localWire,wire,h.symm]
  simp only [ite_true,routed]
  apply sum_congr rfl
  intro k _
  simp [localWire,wire,h.symm,Equiv.symm_apply_eq]
  split
  · rename_i eq
    rw [show (geometry l k).symm j = i by rwa [Equiv.symm_apply_eq],ite_eq_left eq.symm]
  rename_i eq
  rw [ite_eq_right (Ne.symm eq)]

end PureHeat.Mechanics
