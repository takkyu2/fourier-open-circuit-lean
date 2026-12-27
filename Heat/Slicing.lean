module

public import Heat.ClockVolume

/-! Tonelli on the open periodic cell with its exact height-dependent rectangular sections. -/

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

variable {F : Frame l → ENNReal}

theorem reference_ae (l : Size d) :
    ∀ᵐ a ∂reference (geometry l) 0, a.1 ∈ box (geometry l) 0 :=
  (reference_map l).quasiMeasurePreserving.ae (ae_restrict_mem (box_open _ _).measurableSet)

theorem fiber_integral (h : Measurable F) :
    (∫⁻ x in inside l, F x) =
      ∫⁻ a, ∫⁻ y in fiberSet a.1, F (mount a.1 y) ∂volume ∂reference (geometry l) 0 := by
  let W := (inside l).indicator F
  let M := Function.uncurry (mount (l:=l))
  have m : Measurable W := h.indicator (inside_meas l)
  have n : Measurable (W ∘ M) := m.comp (relabel_volume l).measurable
  have g : Measurable (fun a : Circle l => ∫⁻ y, W (mount a y)) :=
    Measurable.lintegral_prod_right (show Measurable (Function.uncurry
      (fun a y => W (mount a y))) from n)
  have v : (volume : Measure (Circle l × Fiber l)) = volume.prod volume := rfl
  rw [← lintegral_indicator (inside_meas l),← (relabel_volume l).lintegral_comp m,
    v]
  erw [lintegral_prod _ n.aemeasurable]
  change (∫⁻ a : Circle l, ∫⁻ y, W (mount a y)) = _
  have cap : (∫⁻ a : Circle l, ∫⁻ y, W (mount a y)) =
      ∫⁻ a in box (geometry l) 0, ∫⁻ y, W (mount a y) := by
    rw [← lintegral_indicator (box_open _ _).measurableSet]
    apply lintegral_congr
    intro a
    by_cases ha : a ∈ box (geometry l) 0
    · rw [Set.indicator_of_mem ha]
    rw [Set.indicator_of_notMem ha]
    simp [W,mem_inside,ha]
  rw [cap,← (reference_map l).lintegral_comp g]
  · refine lintegral_congr_ae ((reference_ae l).mono fun a h => ?_)
    dsimp only
    rw [← lintegral_indicator (fiberSet_meas a.1)]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ fiberSet a.1 <;> simp [W,mem_inside,h,hy]

end PureHeat.Mechanics
