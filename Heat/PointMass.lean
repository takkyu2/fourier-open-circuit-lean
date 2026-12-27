module

public import Heat.Tent

/-! No off-origin atoms via triangular kernels and dominated convergence. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {D : Ω → ℝ} {t : ℝ}

def pointMass (μ : Measure Ω) (D : Ω → ℝ) (t : ℝ) :=
  ∫ x, if D x = t then (1:ℝ) else 0 ∂μ

theorem pointMass_nn (μ : Measure Ω) (D : Ω → ℝ) (t : ℝ) : 0 ≤ pointMass μ D t :=
  integral_nonneg (fun x => by split <;> norm_num)

theorem tent_point (h : Measurable D) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, tent n (D x - t) ∂μ) atTop (𝓝 (pointMass μ D t)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun _ => Measurable.aestronglyMeasurable (by unfold tent;fun_prop)) (integrable_const _) ?_ ?_
  · exact fun _ => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (tent_nn ..)]
      exact tent_le (by positivity) _
  apply ae_of_all
  intro x
  by_cases p : D x = t
  · simp [p,tent]
  have a : 0 < |D x-t| := abs_pos.mpr (sub_ne_zero.mpr p)
  rw [ite_eq_right p]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/|D x-t|))]
    with n hn
  exact (max_eq_left (sub_nonpos.mpr ((div_le_iff₀ a).mp hn))).symm

theorem atoms_zero (h : Measurable D) (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => pointMass μ D (t * (1/2)^n)) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => t*(1/2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul t
  rw [← integral_zero Ω ℝ (μ:=μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun _ => (Measurable.ite (measurableSet_eq_fun h measurable_const)
      measurable_const measurable_const).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun _ => ae_of_all _ fun _ => by split <;> norm_num
  apply ae_of_all
  intro x
  refine tendsto_const_nhds.congr' ?_
  by_cases p : D x = 0
  · exact Eventually.of_forall fun n => (ite_eq_right (p ▸ Ne.symm
      (mul_ne_zero ht (pow_ne_zero n (by norm_num))))).symm
  filter_upwards [a.eventually (eventually_ne_nhds (Ne.symm p))] with n hn
  exact (ite_eq_right hn.symm).symm


theorem no_peak (h : Measurable D) (ht : t ≠ 0)
    (even : ∀ s, pointMass μ D (-s) = pointMass μ D s)
    (mid : ∀ s r, pointMass μ D s * pointMass μ D r ≤ pointMass μ D ((s+r)/2)^2) :
    pointMass μ D t = 0 := by
  have peak (s : ℝ) : pointMass μ D s ≤ pointMass μ D 0 := by
    have a := mid s (-s)
    rw [even,add_neg_cancel,zero_div,← sq] at a
    exact le_of_sq_le_sq a (pointMass_nn ..)
  have next (s : ℝ) : pointMass μ D s ≤ pointMass μ D (s/2) := by
    have a := mid s 0
    rw [add_zero] at a
    refine le_of_sq_le_sq ?_ (pointMass_nn ..)
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (peak s) (pointMass_nn ..)).trans a
  have lower (n : ℕ) : pointMass μ D t ≤ pointMass μ D (t*(1/2)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact ih.trans (next _)
  exact le_antisymm (ge_of_tendsto (atoms_zero h ht) (Eventually.of_forall lower)) (pointMass_nn ..)

theorem no_atom (h : Measurable D) (a : pointMass μ D t = 0) : ∀ᵐ x ∂μ, D x ≠ t := by
  have m : MeasurableSet {x | D x = t} := measurableSet_eq_fun h measurable_const
  change (∫ x, {x | D x = t}.indicator (fun _ => (1:ℝ)) x ∂μ) = 0 at a
  rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one,measureReal_eq_zero_iff] at a
  exact ae_iff.mpr (by simpa using a)

end PureHeat.PL
