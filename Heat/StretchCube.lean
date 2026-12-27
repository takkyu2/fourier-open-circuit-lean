module

public import Heat.GasDensity

/-! Scale an open unit cube. The determinant supplies the unnormalized volume of the rectangle. -/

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

def crate (D : I → ℝ) := {u : I → ℝ | ∀ i, u i ∈ Set.Ioo 0 (D i)}

omit [Fintype I] in
theorem stretch_meas (D : I → ℝ) : Measurable (dilateCube D) := by unfold dilateCube;fun_prop

theorem crate_meas (D : I → ℝ) : MeasurableSet (crate D) := by
  unfold crate
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioo

omit [Fintype I] in
theorem crate_preimage {D : I → ℝ} (p : ∀ i, 0 < D i) :
    dilateCube D ⁻¹' crate D = cube I := by
  ext v
  simp only [dilateCube,Set.mem_preimage,crate,cube,Gate.unit,Set.mem_ofPred_eq,Set.mem_Ioo]
  refine forall_congr' fun i => and_congr ?_ ?_
  · exact mul_pos_iff_of_pos_left (p i)
  exact mul_lt_iff_lt_one_right (p i)

open Matrix in
theorem stretch_volume {D : I → ℝ} (p : ∀ i, 0 < D i) :
    ENNReal.ofReal (∏ i, D i) • volume.map (dilateCube D) = volume := by
  classical
  have k : 0 < ∏ i, D i := prod_pos fun i _ => p i
  have h : (diagonal D).det ≠ 0 := by rw [det_diagonal];exact k.ne'
  have m := Real.smul_map_diagonal_volume_pi h
  have q : ⇑(toLin' (diagonal D)) = dilateCube D := by
    ext x i
    simp [dilateCube,diagonal_toLin']
  rwa [q,det_diagonal,abs_of_pos k] at m

theorem stretch_cube {D : I → ℝ} (p : ∀ i, 0 < D i) :
    ENNReal.ofReal (∏ i, D i) • (stream I).map (dilateCube D) = volume.restrict (crate D) := by
  have h := congrArg (fun μ : Measure (I → ℝ) => μ.restrict (crate D)) (stretch_volume p)
  rw [Measure.restrict_smul,Measure.restrict_map (stretch_meas _) (crate_meas _),
    crate_preimage p] at h
  rwa [stream_flat]

end PureHeat.Mechanics
