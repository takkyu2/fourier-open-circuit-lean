module

public import Heat.ScanDerivative
public import Heat.Observations

/-! Derivatives of the positive physical energy shares, including every neighboring interaction. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {k m : Turns l} {b : Origin l}

variable {α β : Index l} {p q : State l}

theorem smooth_port (b : Bool) (i : SitesOf l) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Frame l => port b i x.2.1) := by
  cases b <;> simp only [port,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem port_line (b : Bool) (i : SitesOf l) (x v : Frame l) :
    HasDerivAt (fun t => port b i (line x v t).2.1) (port b i v.2.1) 0 := by
  have p := ((hasDerivAt_id' (0:ℝ)).mul_const (port b i v.2.1)).const_add (port b i x.2.1)
  rw [one_mul] at p
  cases b <;> exact p

theorem smooth_share (p : x ∈ domain w l) (b : Bool) (i : SitesOf l) :
    ContDiffAt ℝ (⊤ : ℕ∞) (share w b i) x := by
  refine (smooth_port b i).contDiffAt.add (contDiffAt_const.mul ?_)
  unfold sumAt
  apply ContDiffAt.sum
  exact fun k _ => smooth_scan p smooth_G _

def changeOf (w : ℝ) (b : Bool) (i : SitesOf l) (x v : Frame l) :=
  port b i v.2.1 + orientation b *
    sumAt (geometry l) (fun e => scan w g e x * (-v.1.1 e.1)) b i

theorem share_line (p : x ∈ domain w l) (b : Bool) (i : SitesOf l) (v : Frame l) :
    HasDerivAt (fun t => share w b i (line x v t)) (changeOf w b i x v) 0 := by
  unfold share changeOf sumAt
  refine (port_line b i x v).add (HasDerivAt.const_mul _ ?_)
  apply HasDerivAt.fun_sum
  exact fun k _ => scan_line p _ _

theorem dshare (p : x ∈ domain w l) (b : Bool) (i : SitesOf l) (v : Frame l) :
    fderiv ℝ (share w b i) x v = changeOf w b i x v :=
  (f_line (smooth_share p b i) v).unique (share_line p b i v)

end PureHeat.Mechanics
