module

public import Heat.LocalMeasure
public import Heat.SampleReading
public import Heat.EnvironmentLaw

/-! The exact finite-volume distribution of a full local reading is independent of the observation site. -/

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

theorem view_mp (ht : 0 < T) (u : Fits J l) (i : SitesOf l) :
    MeasurePreserving (view J i) (equilibrium T l) (localMeasure T J (periodLaw l)) := by
  have := eq_prob ht l
  have := colors_prob ht d
  have := localMeasure_prob ht J (periodLaw l)
  have p := (meas_view J i).aemeasurable (μ:=equilibrium T l)
  refine ⟨meas_view J i,ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_⟩
  have m : Measurable (fun z => F (view J i z)) := F.continuous.measurable.comp (meas_view J i)
  have k : Integrable (fun z => F (view J i z)) (equilibrium T l) :=
    Integrable.of_bound m.aestronglyMeasurable ‖F‖ (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  have b := toBox_mp ht l i
  have e : Integrable (fun z => F (view J i (toBox l i z))) ((angles l).prod (colors T d)) :=
    (b.integrable_comp k.1).mpr k
  have a : Measurable (fun x : Relative d => colorAvg T J F x.1) :=
    (colors_meas ht F.continuous.measurable).comp measurable_subtype_coe
  rw [integral_map p F.continuous.aestronglyMeasurable,← expect_push b m,
    integral_prod _ e,integral_local ht (periodLaw l) F.continuous.measurable (F.integrable _),
    ← (period_mp l).map_eq,integral_map (period_mp l).measurable.aemeasurable a.aestronglyMeasurable]
  simp_rw [sample_eq u]
  exact root_mean l i (colorAvg T J F)

end PureHeat.Charges
