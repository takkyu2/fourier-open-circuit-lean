module

public import Heat.Liouville

/-! Recover unweighted Liouville volume by cancelling the positive Gibbs density. -/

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

def raise (T : ℝ) (x : Frame l) :=
  (gibbsFactor l T)⁻¹ * ENNReal.ofReal (Real.exp (T⁻¹*H x))

theorem raise_meas (l : Size d) (T : ℝ) : Measurable (raise (l:=l) T) := by
  unfold raise H Circuit.energy
  fun_prop

theorem raised_volume (ht : 0 < T) (l : Size d) :
    (canonical T l).withDensity (raise T) = liouville l := by
  have h : Measurable (fun x : Frame l => ENNReal.ofReal (Real.exp (-(T⁻¹*H x)))) :=
    frame_energy_meas _ _
  have p := factor_finite ht l
  refine Eq.trans ?_ (withDensity_one (μ:=liouville l))
  rw [canonical,withDensity_smul_measure,← withDensity_mul _ h (raise_meas _ _),
    ← withDensity_smul' _ _ p.2]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,raise,Pi.one_apply]
  rw [← mul_assoc,mul_mul_mul_comm,ENNReal.mul_inv_cancel p.1.ne' p.2,one_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    ENNReal.ofReal_one]

end PureHeat.Mechanics
