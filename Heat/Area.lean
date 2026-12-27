module

public import Heat.Power

/-! Second moments of the time integral. All exchanges of integrals are justified in L². -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Process

open Circuit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B t : ℝ} {j : ℝ → Ω → ℝ}

def area (j : ℝ → Ω → ℝ) (t : ℝ) (z : Ω) := ∫ v in 0..t, j v z

theorem Power.area_deriv (h : Power μ j B) (z : Ω) (t : ℝ) :
    HasDerivAt (fun v => area j v z) (j t z) t :=
  intervalIntegral.integral_hasDerivAt_right ((h.cont z).intervalIntegrable _ _)
    (h.cont z).stronglyMeasurable.stronglyMeasurableAtFilter (h.cont z).continuousAt

theorem Power.area_meas (h : Power μ j B) (t : ℝ) : Measurable (area j t) := by
  have e (a b : ℝ) : Measurable (fun z => ∫ v in Set.Ioc a b, j v z) :=
    (h.meas.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Set.Ioc a b))).measurable
  exact (e 0 t).sub (e t 0)

theorem Power.area_joint (h : Power μ j B) : Measurable (Function.uncurry (area j)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun z => continuous_iff_continuousAt.mpr fun t => (h.area_deriv z t).continuousAt)
    h.area_meas

theorem Power.point_bound (h : Power μ j B) (ht : 0 ≤ t) (z : Ω) :
    area j t z ^ 2 ≤ t * ∫ r in Set.Ioc (0:ℝ) t, j r z ^ 2 := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have m : MemLp (fun r => j r z) 2 ν :=
    (memLp_two_iff_integrable_sq (h.cont z).aestronglyMeasurable).mpr
      (((h.cont z).pow 2).intervalIntegrable 0 t).1
  have l := cov_sq (memLp_const (1:ℝ)) m
  simp [ms,cov,ν,Real.volume_real_Ioc,ht] at l
  rw [area,intervalIntegral.integral_of_le ht]
  exact l

variable [SFinite μ]

theorem Power.joint_lp (h : Power μ j B) (t : ℝ) :
    MemLp (Function.uncurry j) 2 ((volume.restrict (Set.Ioc (0:ℝ) t)).prod μ) :=
  ms_bundle h.meas h.lp h.bound

theorem Power.area_lp (h : Power μ j B) (ht : 0 ≤ t) :
    MemLp (area j t) 2 μ ∧ ms μ (area j t) ≤ t^2*B := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  let F := fun r z => j r z ^ 2
  have ij : Integrable (Function.uncurry F) (ν.prod μ) := (h.joint_lp t).integrable_sq
  have ir : Integrable (fun z => t * ∫ r, F r z ∂ν) μ :=
    ij.integral_prod_right.const_mul _
  have ia : Integrable (fun z => area j t z ^ 2) μ := by
    refine ir.mono' ((h.area_meas t).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h.point_bound ht z
  refine ⟨(memLp_two_iff_integrable_sq (h.area_meas t).aestronglyMeasurable).mpr ia,
    (integral_mono ia ir (h.point_bound ht)).trans ?_⟩
  rw [integral_const_mul,← integral_integral_swap ij,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht
  have i : Integrable (fun r => ms μ (j r)) ν := ij.integral_prod_left
  have e := integral_mono i (integrable_const B) h.bound
  simpa [ν,Real.volume_real_Ioc,ht,F,ms] using e

theorem Power.area_bundle (h : Power μ j B) (t : ℝ) :
    MemLp (Function.uncurry (area j)) 2 ((volume.restrict (Set.Ioc (0:ℝ) t)).prod μ) := by
  refine ms_bundle_ae h.area_joint ?_ (B := t^2*B) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (h.area_lp hr.1.le).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hb := (ms_pos _ _).trans (h.bound 0)
    exact (h.area_lp hr.1.le).2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2 2) hb)

omit [SFinite μ] in
theorem Power.area_path (h : Power μ j B) (t : ℝ) (z : Ω) :
    area j t z ^ 2 = 2 * ∫ r in 0..t, area j r z * j r z := by
  let f := fun r => area j r z ^ 2
  have d (r) : HasDerivAt f (2 * (area j r z * j r z)) r := by
    have dr := (h.area_deriv z r).pow 2
    simp only [pow_one,Nat.cast_ofNat,Nat.reduceSub,mul_assoc] at dr
    exact dr
  have c : Continuous (fun r => area j r z) :=
    continuous_iff_continuousAt.mpr fun r => (h.area_deriv z r).continuousAt
  rw [← intervalIntegral.integral_const_mul]
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun r _ => d r)
    ((continuous_const.mul (c.mul (h.cont z))).intervalIntegrable _ _)
  simpa [f,area] using a.symm

theorem Power.area_cov (h : Power μ j B) (ht : 0 ≤ t) {f : Ω → ℝ} (mf : Measurable f)
    (lf : MemLp f 2 μ) : cov μ (area j t) f = ∫ r in 0..t, cov μ (j r) f := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have c : MemLp (Function.uncurry (fun _ : ℝ => f)) 2 (ν.prod μ) :=
    ms_bundle (f := fun _ => f) (mf.comp measurable_snd) (fun _ => lf)
      (B := ms μ f) (fun _ => le_rfl)
  have i : Integrable (Function.uncurry fun r z => j r z * f z) (ν.prod μ) :=
    (h.joint_lp t).integrable_mul c
  simp only [cov,area,intervalIntegral.integral_of_le ht]
  simp_rw [← integral_mul_const]
  exact (integral_integral_swap i).symm

theorem Power.green (h : Power μ j B) (hs : Steady μ j) (ht : 0 ≤ t) :
    ms μ (area j t) = 2 * primitive (primitive (K μ j)) t := by
  have i : Integrable (Function.uncurry fun r z => area j r z * j r z)
      ((volume.restrict (Set.Ioc (0:ℝ) t)).prod μ) :=
    (h.area_bundle t).integrable_mul (h.joint_lp t)
  have e (r) (hr : 0 ≤ r) : cov μ (area j r) (j r) = primitive (K μ j) r := by
    rw [h.area_cov hr (slice_meas h.meas r) (h.lp r)]
    simp only [hs _ _]
    rw [intervalIntegral.integral_comp_sub_left (K μ j),sub_self,sub_zero]
    rfl
  unfold ms
  simp_rw [h.area_path t]
  rw [integral_const_mul]
  congr 1
  change (∫ z, (∫ r in 0..t, area j r z * j r z) ∂μ) = ∫ r in 0..t, primitive (K μ j) r
  simp only [intervalIntegral.integral_of_le ht]
  rw [← integral_integral_swap i]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact e r hr.1.le

end PureHeat.Process
