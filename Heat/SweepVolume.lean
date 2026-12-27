module

public import Heat.MeasureFlow

/-! Pass between the fixed-angle right section and the incoming section without a volume factor. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Gibbs

/-- Measurable extension of the fixed-angle evolution away from admissible heights. -/
def sweep (r t : ℝ) (x : Frame l) :=
  replaceGas x (mesh (geometry l) (asLift x.1.1).1 r t x.2.1)

theorem sweep_eq (h : short (geometry l) x.1.1) (r t : ℝ) :
    sweep r t x = go r t x := by
  rw [sweep,asLift_val h];rfl

theorem sweep_meas (hd : dimensions d) (l : Size d) (r t : ℝ) :
    Measurable (sweep (l:=l) r t) :=
  measurable_fst.prodMk (((mesh_env hd (geometry l) r t).comp
    (measurable_fst.comp (extract_meas l))).prodMk (measurable_snd.comp measurable_snd))

theorem sweep_law (hd : dimensions d) (ht : 0 < T) (l : Size d) (r t : ℝ) :
    MeasurePreserving (sweep r t) (canonical T l) (canonical T l) := by
  have k := canonical_mp ht l
  have u : sweep r t ∘ coordinates (l:=l) = coordinates ∘ Charges.slide r t := by
    funext x
    rw [Function.comp_apply,sweep_eq (x:=coordinates x) x.1.1.2]
    rfl
  refine ⟨sweep_meas hd _ _ _,?_⟩
  exact (show _ = (Charges.equilibrium T l).map (sweep r t ∘ coordinates) by
    rw [← Measure.map_map (sweep_meas hd _ _ _) k.measurable,k.map_eq]).trans (by
      rw [u];exact (k.comp (Charges.slide_mp hd ht l r t)).map_eq)

theorem sweep_volume (hd : dimensions d) (l : Size d) (r t : ℝ) :
    MeasurePreserving (sweep r t) (liouville l) (liouville l) := by
  rw [← raised_volume zero_lt_one]
  refine preserve_density (sweep_law hd zero_lt_one l r t) _ (raise_meas _ _) fun x => ?_
  have h : H (sweep r t x) = H x :=
    conservation ((asLift x.1.1).2.spacing hd) r t _
  rw [raise,raise,h]

theorem frame_borel (l : Size d) : BorelSpace (Frame l) := by
  have : BorelSpace (Field (SitesOf l)) := inferInstance
  have : BorelSpace (Gas l) := inferInstance
  have : BorelSpace (Drum l) := inferInstance
  have : BorelSpace (Gas l × Drum l) := inferInstance
  infer_instance

theorem wrap_meas (b : Origin l) : Measurable (wrap b) := by
  have := frame_borel l
  have m : Measurable (laps b) :=
    measurable_pi_iff.mpr fun i => ((angle_cont i).measurable.sub_const (b i:ℝ)).floor
  unfold wrap deck
  fun_prop

end PureHeat.Mechanics
