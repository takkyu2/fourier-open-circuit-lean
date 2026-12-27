module

public import Heat.Extraction
public import Heat.Scan

/-! The physical-cell tilt and the actual measured finite-volume sample, including oscillator phase. -/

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

theorem tilt_left {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure ν] {f : A → ℝ} (h : Measurable f) :
    tilt (μ.prod ν) (f ∘ Prod.fst) = (tilt μ f).prod ν := by
  have k : avg (μ.prod ν) (f ∘ Prod.fst) = avg μ f := expect_push measurePreserving_fst h
  rw [tilt,tilt,k]
  exact (prod_withDensity_left (μ:=μ) (ν:=ν) (h.div_const (avg μ f)).ennreal_ofReal).symm

def ratio (U : ℝ) (P : SitesOf l → ℝ) (x : Frame l) :=
  densityRatio U P (geometry l) (extract x).1

def shiftedLaw (U : ℝ) (P : SitesOf l → ℝ) := tilt (canonical U l) (ratio U P)

theorem ratio_m (hd : dimensions d) (P : SitesOf l → ℝ) (U : ℝ) : Measurable (ratio U P) :=
  (ratio_meas hd _ _ _).comp (measurable_fst.comp (extract_meas _))

theorem shifted_mp (hd : dimensions d) (hu : 0 < U) (P : SitesOf l → ℝ) :
    MeasurePreserving extract (shiftedLaw U P)
      ((gibbs U P (geometry l) (angles l)).prod (stream (SitesOf l))) := by
  rw [gibbs,← tilt_left _ _ (ratio_meas hd _ _ _)]
  let f : Rotating l → ℝ := densityRatio U P (geometry l) ∘ Prod.fst
  have h : Measurable f := (ratio_meas hd U P (geometry l)).comp measurable_fst
  have e : ratio U P = f ∘ extract := rfl
  rw [shiftedLaw,e]
  exact tilt_mp (extract_mp hu l) h

theorem valid_ae (T : ℝ) (l : Size d) : ∀ᵐ x ∂canonical T l, x ∈ inside l :=
  Measure.ae_smul_measure
    ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (inside_meas _))) _

theorem extraction_energy (hd : dimensions d) (h : short (geometry l) x.1.1) (i : SitesOf l) :
    Lattice.energy (geometry l) i 0 (extract x).1 = cell (geometry l) x.1.1 i 0 x.2.1 := by
  simp only [Lattice.energy,extract,asLift_val h,mesh,(h.spacing hd).route_self]

theorem ratio_weight_valid (hd : dimensions d) (g : Range P m U) :
    Weight (canonical U l) (ratio U P) := by
  refine ⟨ratio_m hd P U,fun _ => Real.exp_pos _,?_⟩
  filter_upwards [valid_ae U l] with x h
  have p := h.2.2
  refine Real.exp_le_one_iff.mpr (sum_nonpos fun i _ => ?_)
  rw [extraction_energy hd p.short]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (g.beta_nonneg _))
    (add_pos (positive_component hd p false i) (positive_component hd p true i)).le

end PureHeat.Mechanics
