module

public import Heat.SpinChart

/-! Identification with the exact energy, current and displacement processes used in the transport limits. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {α β : Index l} {p q : State l}

theorem wrap_evolve (h : short (geometry l) x.1.1) (t : ℝ) :
    (wrap 0 (evolve x t)).1.1 = (Charges.rotate t ⟨x.1.1,h⟩).1 :=
  wrap_time (x:=go 0 t x) h t

theorem observe_part (hd : dimensions d) (h : short (geometry l) x.1.1)
    (k : p.val = wrap 0 (evolve x t)) (b : Bool) (i : SitesOf l) :
    partE b i p = component (geometry l) x.1.1 b i t (mesh (geometry l) x.1.1 0 t x.2.1) := by
  rw [partE,k,wrap_evolve h,Charges.energy_rebase hd,add_zero]
  exact congrArg (component (geometry l) x.1.1 b i t) (evolve_gas x t)

theorem observe_current (hd : dimensions d) (h : short (geometry l) x.1.1)
    (k : p.val = wrap 0 (evolve x t)) (i : SitesOf l) (j : Fin d) :
    edgeJ i j p = bond (geometry l) x.1.1 i j t (mesh (geometry l) x.1.1 0 t x.2.1) := by
  rw [edgeJ,k,wrap_evolve h,bond,current,Charges.train_rebase hd,add_zero]
  exact congrArg (bond (geometry l) x.1.1 i j t) (evolve_gas x t)

theorem observe_pos (hd : dimensions d) (h : short (geometry l) x.1.1)
    (k : p.val = wrap 0 (evolve x t)) (i : SitesOf l) :
    posX i p =
      oscillatorX (geometry l) x.1.1 i (x.1.2 i) t (mesh (geometry l) x.1.1 0 t x.2.1) := by
  rw [posX,observe_part hd h k,k,oscillatorX,spinX,spinX]
  congr 1
  change wave false (2*Real.pi*((evolve x t).1.2 i - (laps 0 (evolve x t) (some i) : ℝ))) = _
  rw [wave_turn,evolve_second]
  rfl

theorem observed (hd : dimensions d) (h : short (geometry l) x.1.1)
    (k : p.val = wrap 0 (evolve x t)) : Observed x t p := by
  exact fun i => ⟨congrArg₂ (· + ·) (observe_part hd h k false i) (observe_part hd h k true i),
    observe_pos hd h k i,observe_current hd h k i⟩

end PureHeat.Mechanics
