module

public import Heat.CellWeights

/-! Local Gibbs is exactly the normalized exponential of the actual cell energies on full phase space. -/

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

theorem exp_cell (hd : dimensions d) (h : short (geometry l) x.1.1) (U : ℝ) (P : SitesOf l → ℝ) :
    ENNReal.ofReal (Real.exp (-(U⁻¹ * H x))) * ENNReal.ofReal (ratio U P x) =
      densityCell P x := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,ratio,densityRatio,← Real.exp_add,densityCell,H,
    ← sum_cells (geometry l) x.1.1 0,mul_sum,← sum_neg_distrib,← sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [extraction_energy hd h,beta]
  simp only [div_eq_mul_inv]
  ring

theorem scaled_cell (hd : dimensions d) (g : Range P m U) :
    shiftedLaw U P =
      (gibbsFactor l U * ENNReal.ofReal (avg (canonical U l) (ratio U P))⁻¹) • thermal P := by
  have := canonical_prob g.upper l
  have m := ratio_weight_valid hd g
  let r := avg (canonical U l) (ratio U P)
  have f : Measurable (fun x : Frame l => ENNReal.ofReal (Real.exp (-(U⁻¹*H x)))) :=
    frame_energy_meas _ _
  let w (x : Frame l) := ENNReal.ofReal (ratio U P x / r)
  have p : Measurable w := (m.meas.div_const _).ennreal_ofReal
  change (canonical U l).withDensity w = (gibbsFactor l U * ENNReal.ofReal r⁻¹) • thermal P
  rw [canonical,withDensity_smul_measure,← withDensity_mul _ f p,mul_smul,thermal,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply congrArg (gibbsFactor l U • ·)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (inside_meas l)] with x h
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,w,div_eq_mul_inv,
    ENNReal.ofReal_mul (m.pos x).le]
  rw [← exp_cell hd h.2.2.short U P]
  ac_rfl

theorem normalized_of_scaled {A : Type} [MeasurableSpace A] {μ : Measure A} {c : ENNReal}
    (h : IsProbabilityMeasure (c • μ)) :
    0 < μ Set.univ ∧ μ Set.univ ≠ ⊤ ∧ c = (μ Set.univ)⁻¹ := by
  have t : c * μ Set.univ = 1 := by
    simpa only [smul_apply,smul_eq_mul] using h.measure_univ
  have k : c ≠ 0 := left_ne_zero_of_mul (t ▸ one_ne_zero)
  have g : μ Set.univ ≠ 0 := right_ne_zero_of_mul (t ▸ one_ne_zero)
  have p : μ Set.univ ≠ ⊤ := by
    intro s
    rw [s,ENNReal.mul_top k] at t
    exact ENNReal.top_ne_one t
  refine ⟨pos_iff_ne_zero.mpr g,p,?_⟩
  rw [← ENNReal.mul_inv_cancel_right (a:=c) g p,t,one_mul]

theorem local_gibbs (hd : dimensions d) (g : Range P m U) :
    0 < thermal P Set.univ ∧ thermal P Set.univ ≠ ⊤ ∧ shiftedLaw U P = ensemble P := by
  have := canonical_prob g.upper l
  have h : IsProbabilityMeasure (shiftedLaw U P) := (ratio_weight_valid hd g).prob
  rw [scaled_cell hd g] at h
  obtain ⟨a,b,c⟩ := normalized_of_scaled h
  exact ⟨a,b,by rw [scaled_cell hd g,c];rfl⟩

end PureHeat.Mechanics
