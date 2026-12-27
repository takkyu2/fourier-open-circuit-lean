module

public import Heat.GasDensity

/-! The exact Boltzmann factor with respect to ordinary volume on the open gas coordinates. -/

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

def factor (l : Size d) (T : ℝ) :=
  ENNReal.ofReal (((T⁻¹)^2)^Fintype.card (SitesOf l))

def expH (T : ℝ) (ξ : Gas l) := ENNReal.ofReal (Real.exp (-(T⁻¹ * Circuit.energy ξ)))

theorem factor_pos (ht : 0 < T) (l : Size d) : 0 < factor l T :=
  ENNReal.ofReal_pos.mpr (by positivity)

theorem expH_meas (l : Size d) (T : ℝ) : Measurable (expH (l:=l) T) := by
  unfold expH Circuit.energy
  fun_prop

theorem pdf_on_legal (ht : 0 < T) (p : legal ξ) :
    gasPDF T ξ = factor l T * expH T ξ := by
  have u : ξ.2.1 ∈ cube (Wire l) := fun e => (p.2 e).1
  have v : ξ.2.2 ∈ cube (Wire l) := fun e => (p.2 e).2
  simp only [gasPDF,pairFlag,boxFlag,Set.indicator_of_mem u,Set.indicator_of_mem v,
    Pi.one_apply,mul_one,pairPDF,singlePDF,productWeight,← prod_mul_distrib]
  have eq (i) := Gate.boltz_total T ht (ξ.1.1 i,ξ.1.2 i) (p.1 i).1 (p.1 i).2
  unfold Gate.boltz at eq
  simp only [eq]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
    prod_mul_distrib,prod_const,card_univ,← Real.exp_sum,factor,expH,
    ← ENNReal.ofReal_mul (by positivity),sum_neg_distrib,← mul_sum]
  rfl

theorem gas_energy (ht : 0 < T) (l : Size d) :
    Charges.law T l = factor l T • (volume.restrict {ξ : Gas l | legal ξ}).withDensity (expH T) := by
  have p : ∀ᵐ ξ ∂Charges.law T l, ξ ∈ {y | legal y} :=
    (Charges.gas_safe ht l).mono fun _ k => safe_legal k
  rw [← Measure.restrict_eq_self_of_ae_mem p,gas_pdf ht,restrict_withDensity (legal_open l).measurableSet,
    ← withDensity_smul _ (expH_meas _ _)]
  exact withDensity_congr_ae ((ae_restrict_mem (legal_open l).measurableSet).mono
    fun _ h => pdf_on_legal ht h)

end PureHeat.Mechanics
