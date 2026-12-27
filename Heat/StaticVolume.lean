module

public import Heat.LabelSplit
public import Heat.StretchCube

/-! The wall weight is the exact determinant. The remaining coordinates stay independent and uniform. -/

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

abbrev switches (l : Size d) := (stream (MainEdge l)).prod (stream (MainEdge l))

def feed (a : Lift l) (z : Labels l) : Circle l × Drum l :=
  (Charges.phi (a,z),(splitLabels z).2)

theorem phases_mp (a : Lift l) :
    MeasurePreserving (fun p : Circle l => fun i => Int.fract (p i - a.1 i))
      (stream (SitesOf l)) (stream (SitesOf l)) := by
  unfold stream
  rw [Measure.infinitePi_eq_pi]
  exact measurePreserving_pi _ _ (fun i => Charges.frac_mp (a.1 i))

theorem feed_mp (a : Lift l) :
    MeasurePreserving (feed a) (Charges.labelLaw l) ((stream (SitesOf l)).prod (switches l)) :=
  ((phases_mp a).prod (MeasurePreserving.id _)).comp (split_mp l)

def rect (u : Circle l) := crate (broad u) ×ˢ cube (MainEdge l)

theorem rect_meas (u : Circle l) : MeasurableSet (rect u) :=
  (crate_meas _).prod (cube_meas _)

theorem angular_det (a : Lift l) :
    angularWeight (geometry l) a = ENNReal.ofReal (∏ b, broad a.1 b) := by
  rw [angularWeight,Fintype.prod_prod_type]
  simp only [broad,jumpDist,← Real.exp_sum,sum_neg_distrib]

theorem broad_meas (l : Size d) : Measurable (broad (l:=l)) := by
  refine Measurable.of_eval fun i => ?_
  unfold broad wall jumpDist
  fun_prop

theorem deploy_meas (u : Circle l) : Measurable (deploy u) :=
  ((stretch_meas _).comp measurable_fst).prodMk measurable_snd

theorem deploy_volume (a : Lift l) :
    angularWeight (geometry l) a • (switches l).map (deploy a.1) = volume.restrict (rect a.1) := by
  have h := stretch_cube (broad_pos a.1)
  rw [angular_det]
  change _ • Measure.map (Prod.map (dilateCube (broad a.1)) id)
      ((stream (MainEdge l)).prod (stream (MainEdge l))) = _
  rw [← Measure.map_prod_map _ _ (stretch_meas _) measurable_id,Measure.map_id,
    ← Measure.prod_smul_left,h,stream_flat,Measure.prod_restrict]
  rfl

end PureHeat.Mechanics
