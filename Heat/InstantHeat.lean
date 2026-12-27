module

public import Heat.LocalPulse
public import Heat.BulkModel
public import Heat.Rectangles

/-! The physical cell heat can be read on the lattice or any of its periodic quotients by the same finite formula. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ}
  {K J : Finset (Sites d)}

open Band
variable {X : Type} {c : Moves X d} {p : Sites d → X} {e : Edge d}
  {P : Sites d → ℝ} {D : Finset (Sites d)}

abbrev Sheet (d : ℕ) := Sites d → Record d

def pulse (e : Edge d) (y : Sheet d) := instant
  ((y e.1).1 + (slot e:ℝ)/(2*d))
  (((y e.1).2.1,(y (endAt (axes d) true e)).2.2.1),(y e.1).2.2.2 e.2)

def heat (v : Sites d) (y : Sheet d) :=
  ((y v).2.1 + orientation false *
    ∑ a, pulse (localWire (axes d) false v a) y) +
  ((y v).2.2.1 + orientation true *
    ∑ a, pulse (localWire (axes d) true v a) y)

def sheet (p : Sites d → X) (x : Sample c) : Sheet d := read x ∘ p

theorem pulse_eq (hd : dimensions d) (g : Cover c p) (x : Sample c) (e : Edge d) :
    pulse e (sheet p x) =
    partialFlow (wiring c) (phase d x.1.1) (project p e) 0 x.2 := by
  rw [instant_eq (x.1.2.spacing hd)]
  unfold pulse sheet Function.comp
  rw [g.endpt]
  rfl

theorem heat_eq (hd : dimensions d) (g : Cover c p) (x : Sample c) (v : Sites d) :
    heat v (sheet p x) = Lattice.energy c (p v) 0 x := by
  have h (b : Bool) (e : Fin d × Bool) :
      pulse (localWire (axes d) b v e) (sheet p x) =
      partialFlow (wiring c) (phase d x.1.1) (localWire c b (p v) e) 0 x.2 := by
    rw [pulse_eq hd g,localWire,g.edge]
  simp only [heat,h,Lattice.energy,Lattice.mesh,(x.1.2.spacing hd).route_self,cell,component,sumAt]
  rfl

end PureHeat.Bulk
