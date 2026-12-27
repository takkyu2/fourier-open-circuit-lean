module

public import Heat.SpinBracket
public import Heat.BondBracket

/-! Simultaneous smoothness, energy, and full Poisson laws, in intrinsic differential form. -/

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

theorem bracket_iff {F G : Frame l → ℝ} :
    Bracket F G x r ↔ poisson F G x = r := by
  constructor
  · rintro ⟨v,⟨h,g⟩,_⟩
    rwa [poisson,← (field_iff _ _ _).mp h]
  exact fun h => ⟨_,⟨form_dual _,h⟩,fun _ q => (field_iff _ _ _).mp q.1⟩

theorem physical (hd : dimensions d) (p : x ∈ model α) : Physical (build α) x := by
  refine ⟨sum_cells (geometry l) (build α x).val.1.1 0 (build α x).val.2.1,fun i =>
    ⟨fun o => ⟨part_positive hd o i _,smooth_part hd p o i⟩,
     spin_energy (part_positive hd true i _).le _,smooth_probe hd p false i,smooth_probe hd p true i,
     fun j => ⟨bracket_iff.mpr (probe_equal hd p false i j),
       bracket_iff.mpr (probe_equal hd p true i j),bracket_iff.mpr (probe_cross hd p i j)⟩,
     fun j => ⟨smooth_edge hd p i j,bracket_iff.mpr (bond_bracket hd p i j)⟩⟩⟩

end PureHeat.Mechanics
