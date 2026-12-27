module

public import Heat.WindowSample

/-! The joint distribution of all channels of a local equilibrium observation. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open PureHeat.PL
open PureHeat.Spatial (Place dial mark dial_mp index index_inj backLink back_inj
  restrictGas stream_inj)
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {a : Lift l} {r : ℝ} {F G : Reading J → ℝ}

def localMeasure (T : ℝ) (J : Finset (Sites d)) (ν : ProbabilityMeasure (Relative d)) :=
  ((ν : Measure (Relative d)).prod (colors T d)).map
    (fun z => sampleView J z.1.1 z.2)

theorem sample_meas (J : Finset (Sites d)) :
    Measurable (fun z : Relative d × Auxiliary d => sampleView J z.1.1 z.2) :=
  (sampleView_meas J).comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

theorem localMeasure_prob (ht : 0 < T) (J : Finset (Sites d)) (ν : ProbabilityMeasure (Relative d)) :
    IsProbabilityMeasure (localMeasure T J ν) := by
  have := colors_prob ht d
  exact ⟨by rw [localMeasure,Measure.map_apply (sample_meas J) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

def colorAvg (T : ℝ) (J : Finset (Sites d)) (F : Reading J → ℝ) (x : Sites d → ℝ) :=
  ∫ z, F (sampleView J x z) ∂colors T d

theorem colors_meas (ht : 0 < T) (m : Measurable F) : Measurable (colorAvg T J F) := by
  have := colors_prob ht d
  exact ((m.comp (sampleView_meas J)).stronglyMeasurable.integral_prod_right'
    (ν:=colors T d)).measurable

theorem integral_local (ht : 0 < T) (ν : ProbabilityMeasure (Relative d))
    (m : Measurable F) (h : Integrable F (localMeasure T J ν)) :
    (∫ z, F z ∂localMeasure T J ν) =
      ∫ x, colorAvg T J F x.1 ∂(ν : Measure (Relative d)) := by
  have := colors_prob ht d
  have g : Integrable (fun z : Relative d × Auxiliary d => F (sampleView J z.1.1 z.2))
      ((ν : Measure (Relative d)).prod (colors T d)) :=
    (integrable_map_measure m.aestronglyMeasurable
      (sample_meas J).aemeasurable).mp h
  rw [localMeasure,integral_map (sample_meas J).aemeasurable m.aestronglyMeasurable,
    integral_prod _ g]
  rfl

end PureHeat.Charges
