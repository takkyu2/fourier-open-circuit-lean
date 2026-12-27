module

public import Heat.FiniteDensity
public import Heat.GateDomain

/-! Lebesgue density of the joint law of the port momenta and all gate coordinates. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open ProbabilityTheory
variable {I : Type} [Fintype I]

def boxFlag (I : Type) := (cube I).indicator (1 : (I → ℝ) → ENNReal)
def pairFlag (I : Type) (v : Field I) := boxFlag I v.1 * boxFlag I v.2

theorem cube_meas (I : Type) [Countable I] : MeasurableSet (cube I) := by
  unfold cube
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) Gate.unit_meas

theorem stream_flat (I : Type) [Fintype I] : stream I = volume.restrict (cube I) := by
  have q : cube I = Set.pi Set.univ (fun _ : I => Gate.unit) := by ext; simp [cube]
  rw [q,volume_pi,Measure.restrict_pi_pi,stream,Measure.infinitePi_eq_pi]
  rfl

theorem stream_flag (I : Type) [Fintype I] : stream I = volume.withDensity (boxFlag I) := by
  rw [stream_flat,boxFlag,withDensity_indicator_one (cube_meas I)]

theorem flag_meas (I : Type) [Countable I] : Measurable (boxFlag I) :=
  measurable_one.indicator (cube_meas I)

def singlePDF (I : Type) [Fintype I] (T : ℝ) :=
  productWeight (I:=I) (exponentialPDF T⁻¹)
def pairPDF (I : Type) [Fintype I] (T : ℝ) (v : Field I) := singlePDF I T v.1 * singlePDF I T v.2

theorem single_pdf (ht : 0 < T) (I : Type) [Fintype I] :
    Measure.infinitePi (fun _ : I => Gate.law T) = volume.withDensity (singlePDF I T) := by
  have := Gate.prob ht
  rw [Measure.infinitePi_eq_pi]
  have : IsProbabilityMeasure (volume.withDensity (exponentialPDF T⁻¹)) := Gate.prob ht
  exact density_pi (Gate.pdf_meas _) I

theorem single_meas (T : ℝ) (I : Type) [Fintype I] : Measurable (singlePDF I T) :=
  meas_prod (Gate.pdf_meas _)

theorem pair_meas (T : ℝ) (I : Type) [Fintype I] : Measurable (pairPDF I T) :=
  ((single_meas _ _).comp measurable_fst).mul ((single_meas _ _).comp measurable_snd)

theorem pairFlag_meas (I : Type) [Fintype I] : Measurable (pairFlag I) :=
  ((flag_meas _).comp measurable_fst).mul ((flag_meas _).comp measurable_snd)

def gasPDF (T : ℝ) (ξ : Gas l) := pairPDF (SitesOf l) T ξ.1 * pairFlag (Wire l) ξ.2

theorem gas_pdf (ht : 0 < T) (l : Size d) :
    Charges.law T l = volume.withDensity (gasPDF T) := by
  unfold Charges.law eqLaw sectionLaw momenta
  dsimp only
  rw [single_pdf ht,stream_flag,prod_withDensity (single_meas _ _) (single_meas _ _),
    prod_withDensity (flag_meas _) (flag_meas _)]
  exact prod_withDensity (pair_meas _ _) (pairFlag_meas _)

end PureHeat.Mechanics
