module

public import Heat.FrameFiber

/-! A fixed-height change of variables with both exact normalization factors. -/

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

theorem scale_at (a : Circle l) : Measurable (scaled a) :=
  (scale_meas l).comp (measurable_const.prodMk measurable_id)

abbrev rawFiber (T : ℝ) (a : Circle l) :=
  (volume.restrict (cube (SitesOf l))).prod ((Charges.law T l).prod (volume.restrict (rect a)))

theorem scale_law (ht : 0 < T) (a : Lift l) :
    angularWeight (geometry l) a • (fiberLaw T l).map (scaled a.1) = rawFiber T a.1 := by
  have := prob_eq (SitesOf l) (Wire l) ht
  let g := Prod.map (id : Gas l → _) (deploy a.1)
  have m : Measurable g := measurable_id.prodMap (deploy_meas a.1)
  change _ • Measure.map (Prod.map id g) ((stream (SitesOf l)).prod
    ((Charges.law T l).prod (switches l))) = _
  rw [← Measure.map_prod_map _ _ measurable_id m,Measure.map_id,← Measure.prod_smul_right]
  unfold g
  rw [← Measure.map_prod_map _ _ measurable_id (deploy_meas a.1),Measure.map_id,
    ← Measure.prod_smul_right,deploy_volume,stream_flat]

theorem rawF_density (ht : 0 < T) (u : Circle l) :
    rawFiber T u = factor l T •
      (volume.restrict (fiberSet u)).withDensity (fun y => expH T y.2.1) := by
  have : SFinite (volume.restrict {ξ : Gas l | legal ξ}) := inferInstance
  have : SFinite ((volume.restrict {ξ : Gas l | legal ξ}).withDensity (expH T)) := inferInstance
  have : SFinite (volume.restrict (rect u)) := inferInstance
  have m : Measurable (fun z : Gas l × Drum l => expH T z.1) :=
    (expH_meas l T).comp measurable_fst
  rw [rawFiber,gas_energy ht,Measure.prod_smul_left,Measure.prod_smul_right,
    prod_withDensity_left (expH_meas _ _),prod_withDensity_right m,
    Measure.prod_restrict,Measure.prod_restrict]
  rfl

end PureHeat.Mechanics
