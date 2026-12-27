module

public import Heat.SectorVolume

/-! Decompose an arbitrary Borel set in a chart into disjoint translated lifts. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {k : Turns l} {b : Origin l} {A : Set (Frame l)}

theorem copies_disjoint (h : A ⊆ sector b) :
    Pairwise (Function.onFun Disjoint (fun k : Turns l => deck k ⁻¹' A)) := by
  intro i j e
  exact Set.disjoint_left.mpr fun _ p q =>
    e ((deck_sector (h p)).symm.trans (deck_sector (h q)))

theorem wrap_copies (h : A ⊆ sector b) :
    wrap b ⁻¹' A = ⋃ k, deck k ⁻¹' A := by
  ext x
  constructor
  · exact fun e => Set.mem_iUnion.mpr ⟨laps b x,e⟩
  intro u
  obtain ⟨k,p⟩ := Set.mem_iUnion.mp u
  rw [Set.mem_preimage,wrap,deck_sector (h p)]
  exact p

theorem deck_piece (h : MeasurableSet A) (k : Turns l) :
    (liouville l) (deck k ⁻¹' A) = volume (A ∩ deck (-k) ⁻¹' inside l) := by
  have v := deck_volume k
  have j := deck_volume (-k)
  rw [liouville,Measure.restrict_apply (v.measurable h)]
  have eq : deck k ⁻¹' (A ∩ deck (-k) ⁻¹' inside l) = deck k ⁻¹' A ∩ inside l := by
    ext x
    simp only [Set.mem_preimage,Set.mem_inter_iff,deck_twice,neg_add_cancel,deck_zero]
  rw [← eq]
  exact v.measure_preimage (h.inter (j.measurable (inside_meas l))).nullMeasurableSet

theorem mass_copies (h : A ⊆ sector b) (m : MeasurableSet A) :
    (liouville l).map (wrap b) A = ∑' k, volume (A ∩ deck (-k) ⁻¹' inside l) := by
  rw [Measure.map_apply (wrap_meas b) m,wrap_copies h,
    measure_iUnion (copies_disjoint h) (fun k => (deck_volume k).measurable m)]
  exact tsum_congr (deck_piece m)

end PureHeat.Mechanics
