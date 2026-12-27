module

public import Heat.DarbouxIntegral

/-! The complete canonical measure is the normalized Boltzmann tilt of ordinary Darboux volume. -/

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

def canonical (T : ℝ) (l : Size d) :=
  gibbsFactor l T • (liouville l).withDensity (fun x => ENNReal.ofReal (Real.exp (-(T⁻¹*H x))))

theorem canonical_mp (ht : 0 < T) (l : Size d) :
    MeasurePreserving coordinates (Charges.equilibrium T l) (canonical T l) := by
  refine ⟨coordinates_meas l,?_⟩
  ext s hs
  have k : Measurable (s.indicator (1 : Frame l → ENNReal)) := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs,lintegral_map k (coordinates_meas l),full_integral ht k,
    canonical,← lintegral_indicator_one hs,lintegral_smul_measure]
  have h : Measurable (fun x : Frame l => ENNReal.ofReal (Real.exp (-(T⁻¹*H x)))) :=
    frame_energy_meas T l
  rw [lintegral_withDensity_eq_lintegral_mul _ h k]
  rfl

theorem canonical_prob (ht : 0 < T) (l : Size d) : IsProbabilityMeasure (canonical T l) := by
  have := Charges.eq_prob ht l
  constructor
  rw [← (canonical_mp ht l).map_eq,Measure.map_apply (coordinates_meas _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

end PureHeat.Mechanics
