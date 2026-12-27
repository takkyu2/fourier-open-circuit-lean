module

public import Heat.FrameMotion
public import Heat.RecoverVolume

/-! Stationarity of the Liouville and equilibrium measures and regularity of every local Gibbs law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Gibbs Stats
variable {m U : ℝ} {P : SitesOf l → ℝ}

theorem motion_mp (hd : dimensions d) (ht : 0 < T) (l : Size d) (t : ℝ) :
    MeasurePreserving (motion t) (canonical T l) (canonical T l) := by
  have k := canonical_mp ht l
  refine ⟨motion_meas hd _ _,?_⟩
  calc
    _ = (Charges.equilibrium T l).map (motion t ∘ coordinates) := by
      rw [← Measure.map_map (motion_meas hd _ _) k.measurable,k.map_eq]
    _ = (Charges.equilibrium T l).map (coordinates ∘ Charges.advance t) :=
      Measure.map_congr (ae_of_all _ (coordinates_time t))
    _ = canonical T l := (k.comp (Charges.advance_mp hd ht l t)).map_eq

theorem motion_short (x : Frame l) (t : ℝ) : short (geometry l) (motion t x).1.1 :=
  (Charges.rotate t (asLift x.1.1)).2

theorem motion_via (hd : dimensions d) (h : short (geometry l) x.1.1) (s t : ℝ) :
    motion t (motion s x) = motion (s+t) x := by
  have g : short (geometry l) (evolve x s).1.1 := by rw [evolve_first];exact short_offset h s
  rw [motion_exact (motion_short x s),motion_exact h,motion_exact h]
  have u : evolve (wrap 0 (evolve x s)) t = deck (laps 0 (evolve x s)) (evolve x (s+t)) := by
    rw [wrap,evolve_deck hd g,evolve_add hd h]
  rw [u,wrap_deck]

theorem equilibrium_view (hd : dimensions d) (ht : 0 < T) (l : Size d) :
    MeasurePreserving coordinates (Charges.equilibrium T l) (ensemble (fun _ => T)) := by
  rw [constant_law hd ht]
  exact canonical_mp ht _

theorem no_wall_at_any_time (hd : dimensions d) (g : Range P m U) :
    ∀ᵐ x ∂ensemble P, x ∈ inside l ∧ safe x.2.1 ∧
      ∀ t, sound (motion t x) ∧ safe (motion t x).2.1 ∧ H (motion t x) = H x := by
  filter_upwards [profile_safe hd g] with x h
  refine ⟨h.1,h.2,fun t => ?_⟩
  rw [motion_exact h.1.2.2.short]
  have p := sound_always hd h.1.2.2.1 h.2 t
  refine ⟨p.1.deck _,p.2,?_⟩
  change H (moveClock t (go 0 t x)) = H x
  rw [H,move_gas]
  exact H_go hd h.1.2.2.short 0 t

theorem motion_H (hd : dimensions d) (x : Frame l) (t : ℝ) : H (motion t x) = H x :=
  conservation ((asLift x.1.1).2.spacing hd) 0 t _

theorem preserve_volume (hd : dimensions d) (l : Size d) (t : ℝ) :
    MeasurePreserving (motion t) (liouville l) (liouville l) := by
  rw [← raised_volume zero_lt_one]
  exact preserve_density (motion_mp hd zero_lt_one l t) _ (raise_meas _ _)
    (fun x => by rw [raise,raise,motion_H hd])

theorem volume_safe (l : Size d) : ∀ᵐ x ∂liouville l, x ∈ inside l ∧ safe x.2.1 := by
  rw [← raised_volume zero_lt_one]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((valid_ae _ _).and (canonical_safe zero_lt_one _))

end PureHeat.Mechanics
