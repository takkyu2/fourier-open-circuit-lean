module

public import Heat.LocalVolume

/-! Full-measure regular input for every positive profile, with its exact finite-volume marginal. -/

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

theorem canonical_safe (ht : 0 < T) (l : Size d) :
    ∀ᵐ x ∂canonical T l, safe x.2.1 := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have k : MeasurePreserving (fun x : Frame l => x.2.1) (canonical T l) (Charges.law T l) :=
    measurePreserving_snd.comp (measurePreserving_fst.comp (extract_mp ht l))
  exact k.quasiMeasurePreserving.ae (Charges.gas_safe ht l)

theorem profile_prob (hd : dimensions d) (g : Range P m U) :
    IsProbabilityMeasure (ensemble P) := by
  have := canonical_prob g.upper l
  rw [← (local_gibbs hd g).2.2]
  exact (ratio_weight_valid hd g).prob

theorem ensemble_mp (hd : dimensions d) (g : Range P m U) :
    MeasurePreserving extract (ensemble P)
      ((gibbs U P (geometry l) (angles l)).prod (stream (SitesOf l))) :=
  (local_gibbs hd g).2.2 ▸ shifted_mp hd g.upper P

theorem profile_safe (hd : dimensions d) (g : Range P m U) :
    ∀ᵐ x ∂ensemble P, x ∈ inside l ∧ safe x.2.1 := by
  rw [← (local_gibbs hd g).2.2]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((valid_ae _ _).and (canonical_safe g.upper _))

theorem constant_law (hd : dimensions d) (ht : 0 < T) (l : Size d) :
    ensemble (fun _ : SitesOf l => T) = canonical T l := by
  have p : Range (fun _ : SitesOf l => T) T T := ⟨ht,le_rfl,fun _ => le_rfl,fun _ => le_rfl⟩
  have := canonical_prob ht l
  rw [← (local_gibbs hd p).2.2]
  simp [shiftedLaw,tilt,ratio,densityRatio,beta,avg]

end PureHeat.Mechanics
