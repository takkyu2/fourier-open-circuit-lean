module

public import Heat.Liouville
public import Heat.NoStretch

/-! Projection from the complete frame to the sample law of the physical Fourier observables. -/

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

theorem asLift_val (p : short (geometry l) a) : (asLift a).1 = a :=
  ite_eq_left p

theorem asLift_meas (l : Size d) : Measurable (asLift (l:=l)) :=
  (Measurable.ite (short_open (geometry l)).measurableSet measurable_id measurable_const).subtype_mk

theorem extract_meas (l : Size d) : Measurable (extract (l:=l)) := by
  unfold extract
  have := asLift_meas l
  fun_prop

theorem extract_coordinates (z : Box l) :
    extract (coordinates z) = ((z.1.1,z.2),Charges.phi z.1) := by
  have h : asLift z.1.1.1 = z.1.1 := Subtype.ext (asLift_val z.1.1.2)
  simp only [extract,coordinates,h]

theorem extract_mp (ht : 0 < T) (l : Size d) :
    MeasurePreserving extract (canonical T l)
      ((productLaw T (geometry l) (angles l)).prod (stream (SitesOf l))) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have h := (measurePreserving_prodAssoc (angles l) (Charges.law T l) (stream (SitesOf l))).symm.comp
    (Charges.state_mp l ht)
  refine ⟨extract_meas l,?_⟩
  rw [← (canonical_mp ht l).map_eq,Measure.map_map (extract_meas _) (coordinates_meas _)]
  refine (Measure.map_congr (ae_of_all _ fun z => ?_)).trans h.map_eq
  exact extract_coordinates z

end PureHeat.Mechanics
