module

public import Heat.FrameFiber

/-! Lebesgue volume in the clock section and the lifted reference measure. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Charges (Labels Env Mark)
open Gate (coin)

theorem relabel_volume (l : Size d) :
    MeasurePreserving (Function.uncurry (mount (l:=l))) volume volume :=
  (measurePreserving_prodAssoc (volume : Measure (Circle l)) (volume : Measure (Circle l))
    (volume : Measure (Gas l × Drum l))).symm

theorem reference_map (l : Size d) :
    MeasurePreserving (Subtype.val : Lift l → Circle l)
      (reference (geometry l) 0) (volume.restrict (box (geometry l) 0)) := by
  have h : MeasurableEmbedding (Subtype.val : Lift l → Circle l) :=
    MeasurableEmbedding.subtype_coe (short_open (geometry l)).measurableSet
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [reference,Measure.map_apply h.measurable hs,
    Measure.comap_apply _ h.injective h.measurableSet_image' _ (h.measurable hs),
    Measure.restrict_apply (h.measurableSet_image' (h.measurable hs)),Measure.restrict_apply hs]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y,g,rfl⟩,k⟩
    exact ⟨g,k⟩
  rintro ⟨p,q⟩
  exact ⟨⟨⟨x,q.2⟩,p,rfl⟩,q⟩

end PureHeat.Mechanics
