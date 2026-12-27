module

public import Heat.Specification

/-! The infinite autonomous thermal system and local changes of inverse temperature. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

namespace Bulk
open PureHeat.Lattice
variable {d : ℕ} {X : Type} {c : Moves X d}
abbrev Field (d : ℕ) := Sample (axes d)
def sweep (t : ℝ) (a : Heights (axes d)) : Heights (axes d) :=
  ⟨PL.move 0 (Charges.tickMod (a.1 0-t)) a.1,by
    intro j i
    simpa only [PL.move,Pi.add_apply,add_sub_add_right_eq_sub] using a.2 j i⟩
def act (t : ℝ) (z : Field d) : Field d := (sweep t z.1,mesh (axes d) z.1.1 0 t z.2)
def localRatio (P : Sites d → ℝ) (b : ℝ) (K : Finset (Sites d)) (z : Field d) :=
  Real.exp (∑ i ∈ K, (1/b-1/P i)*energy (axes d) i 0 z)
abbrev Record (d : ℕ) := ℝ × ℝ × ℝ × (Fin d × Bool → ℝ × ℝ)
def read (z : Sample c) (i : X) : Record d :=
  (z.1.1 i,z.2.1.1 i,z.2.1.2 i,fun e => (z.2.2.1 (i,e),z.2.2.2 (i,e)))
def observe (J : Finset (Sites d)) (f : Sites d → X) (z : Sample c) : ↥J → Record d :=
  fun i => read z (f i.1)
end Bulk

end PureHeat
