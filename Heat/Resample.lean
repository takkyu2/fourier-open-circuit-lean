module

public import Heat.Equilibrium

/-! A covariance estimate against a conditionally centered test. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {μ : Measure Ω}
  {ν : Measure A} {R : Ω → A → Ω} {f g : Ω → ℝ} {C B : ℝ}

theorem bounded_lp [IsProbabilityMeasure μ] (m : Measurable f) (h : ∀ᵐ x ∂μ, |f x| ≤ C) :
    MemLp f 2 μ :=
  MemLp.of_bound m.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using h)

theorem bounded_ms [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, |f x| ≤ C) :
    ms μ f ≤ C^2 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (f x))
    (integrable_const (C^2)) ?_).trans_eq (by simp)
  exact h.mono fun x hx => sq_le_sq.mpr (hx.trans (le_abs_self _))

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem resample_bound (mp : MeasurePreserving (Function.uncurry R) (μ.prod ν) μ)
    (mf : Measurable f) (lf : MemLp f 2 μ) (mg : Measurable g)
    (z : ∀ᵐ x ∂μ, (∫ a, g (R x a) ∂ν) = 0)
    (hg : ∀ᵐ x ∂μ, |g x| ≤ B) (hc : 0 ≤ C)
    (v : ∀ᵐ x ∂μ, ∀ᵐ a ∂ν, |f (R x a)-f x| ≤ C) :
    |cov μ f g| ≤ C * B := by
  have lg := bounded_lp mg hg
  have a := (mp.integrable_comp (mf.mul mg).aestronglyMeasurable).mpr (lf.integrable_mul lg)
  have b := (mp.integrable_comp mg.aestronglyMeasurable).mpr (lg.integrable (by norm_num))
  rw [cov,← Circuit.expect_push mp (g:=fun x => f x*g x) (mf.mul mg)]
  erw [integral_prod _ a]
  simp only [Function.uncurry,Function.comp_apply,Pi.mul_apply]
  rw [← Real.norm_eq_abs]
  suffices h : ∀ᵐ x ∂μ, ‖∫ y, f (R x y)*g (R x y) ∂ν‖ ≤ C * B by
    simpa using norm_integral_le_of_norm_le_const h
  filter_upwards [z,v,a.prod_right_ae,b.prod_right_ae,
    Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae hg)] with x hx p i j q
  have k : (∫ y, f (R x y)*g (R x y) ∂ν) =
      ∫ y, (f (R x y)-f x)*g (R x y) ∂ν := by
    change Integrable (fun y => f (R x y)*g (R x y)) ν at i
    change Integrable (fun y => g (R x y)) ν at j
    simp only [sub_mul]
    rw [integral_sub i (j.const_mul _),integral_const_mul,hx,mul_zero,sub_zero]
  rw [k]
  suffices h : ∀ᵐ y ∂ν, ‖(f (R x y)-f x)*g (R x y)‖ ≤ C * B by
    simpa using norm_integral_le_of_norm_le_const h
  filter_upwards [p,q] with y u w
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul u w (abs_nonneg _) hc

end PureHeat.Charges
