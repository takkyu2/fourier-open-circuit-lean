module

public import Heat.CanonicalOrbit
public import Heat.Scan

/-! The physical functions on the quotient states in every incoming chart. -/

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

theorem wrap_time (h : short (geometry l) x.1.1) (t : ℝ) :
    (wrap 0 (moveClock t x)).1.1 = (Charges.rotate t ⟨x.1.1,h⟩).1 := by
  funext i
  simp only [wrap,deck,laps,readAngle,move_angle,clockOffset,Pi.zero_apply,Rat.cast_zero,sub_zero,
    Charges.rotate,Charges.reset,PL.move,Charges.tickMod,Pi.add_apply,Int.fract]
  ring

theorem wrap_start (h : short (geometry l) x.1.1) :
    (wrap 0 x).1.1 = (Charges.rotate 0 ⟨x.1.1,h⟩).1 := by
  simpa only [move_id] using wrap_time h 0

theorem part_chart (hd : dimensions d) (p : x ∈ model α) (o : Bool) (i : SitesOf l) :
    partE o i (build α x) = share (radius α) o i x := by
  have k := sound_go hd (width_range α.1) p.1
  rw [partE,build,realize_val k,wrap_start k.1.short,Charges.energy_rebase hd,add_zero]
  exact share_exact hd p.1.1.short (width_range α.1) o i

theorem edge_chart (hd : dimensions d) (p : x ∈ model α) (i : SitesOf l) (j : Fin d) :
    edgeJ i j (build α x) = scan (radius α) g (i,j,true) x := by
  have k := sound_go hd (width_range α.1) p.1
  rw [edgeJ,build,realize_val k,wrap_start k.1.short,bond,current,Charges.train_rebase hd,add_zero]
  exact scan_supported hd p.1.1.short (width_range α.1) g_off _

end PureHeat.Mechanics
