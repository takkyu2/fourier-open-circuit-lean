module

public import Heat.DeckPieces

/-! Every regular angle chart sees exactly ambient volume on its target. -/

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

theorem allot (l : Size d) (A : Set (Frame l)) (h : ∀ x ∈ A, fit x) :
    (⋃ k : Turns l, A ∩ deck (-k) ⁻¹' inside l) =ᵐ[volume] A := by
  filter_upwards [miss_faces l] with x hx
  rw [Set.mem_iUnion]
  constructor
  · exact fun ⟨_,p⟩ => p.1
  intro p
  refine ⟨-laps 0 x,p,?_⟩
  rw [neg_neg,Set.mem_preimage,inside_iff]
  exact ⟨hx,(h x p).deck _⟩

theorem copies_sum (hf : ∀ x ∈ A, fit x) (m : MeasurableSet A) :
    ∑' k, volume (A ∩ deck (-k) ⁻¹' inside l) = volume A := by
  refine (measure_iUnion ?_ (fun k : Turns l =>
    m.inter ((deck_volume (-k)).measurable (inside_meas l)))).symm.trans
      (measure_congr (allot l A hf))
  intro i j e
  refine Set.disjoint_left.mpr fun x p q => e (neg_injective ?_)
  exact (deck_sector (inside_iff.mp p.2).1).symm.trans (deck_sector (inside_iff.mp q.2).1)

theorem wrapped_volume (α : Index l) :
    ((liouville l).map (wrap α.2)).restrict (model α) = volume.restrict (model α) := by
  have := frame_borel l
  ext A m
  rw [Measure.restrict_apply m,Measure.restrict_apply m]
  have q := m.inter (model_open α).measurableSet
  have u : A ∩ model α ⊆ sector α.2 := fun _ h => h.2.2
  exact (mass_copies u q).trans (copies_sum (fun _ h => h.2.1.1) q)

theorem chart_measure (hd : dimensions d) (α : Index l) :
    let f := fun x : Frame l => wrap α.2 (go 0 (-radius α) x)
    AEMeasurable f (liouville l) ∧ ((liouville l).map f).restrict (model α) =
      volume.restrict (model α) := by
  let r := -radius α
  have a : (fun x : Frame l => wrap α.2 (go 0 r x)) =ᵐ[liouville l] wrap α.2 ∘ sweep 0 r := by
    filter_upwards [volume_safe l] with x h
    rw [Function.comp_apply,sweep_eq h.1.2.2.short]
  have u := sweep_volume hd l 0 r
  have k := wrap_meas α.2
  exact ⟨(k.comp u.measurable).aemeasurable.congr a.symm,by
    rw [Measure.map_congr a,← Measure.map_map k u.measurable,u.map_eq,wrapped_volume]⟩

end PureHeat.Mechanics
