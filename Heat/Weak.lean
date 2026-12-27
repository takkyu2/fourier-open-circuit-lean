module

public import Heat.Gaussian

/-! Lévy convergence to the isotropic Gaussian, including the zero-time law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Real ProbabilityTheory
open scoped InnerProductSpace

variable {d : ℕ}

def endpoint (w : Ancestry d) (R : ℝ) : ProbabilityMeasure (Space d) :=
  ⟨w.law (fun z => position R z.1),inferInstance⟩

theorem endpoints (w : Ancestry d) (R : ℝ) (ξ : Space d) :
    charFun (endpoint w R : Measure (Space d)) ξ =
      ((w.val (fun z => Fourier ξ R 0 z.1) : ℝ) : ℂ) +
      ((w.val (fun z => Fourier ξ R (-π/2) z.1) : ℝ) : ℂ) * Complex.I := by
  let μ : Measure (Space d) := endpoint w R
  let f (x : Space d) := Complex.exp (↑⟪x,ξ⟫_ℝ * Complex.I)
  have l : Integrable f μ := by
    refine (integrable_const (1:ℝ)).mono' (by unfold f;fun_prop) ?_
    filter_upwards with y
    simp [f]
  rw [charFun_apply]
  apply Complex.ext
  · change RCLike.re (∫ x, f x ∂μ) = _
    rw [← integral_re l]
    unfold μ endpoint f
    simp only [ProbabilityMeasure.coe_mk,Tree.integral]
    simp [RCLike.re_to_complex,product_wave,Fourier]
  · change RCLike.im (∫ x, f x ∂μ) = _
    rw [← integral_im l]
    unfold μ endpoint f
    simp only [ProbabilityMeasure.coe_mk,Tree.integral]
    simp [RCLike.im_to_complex,product_wave,Fourier,neg_div,← sub_eq_add_neg,Real.cos_sub_pi_div_two]

variable [NeZero d] {a : ℕ → Sites d → ℝ} {w : ℕ → Ancestry d} {i : ℕ → Sites d}
  {k : ℕ → ℤ} {t R : ℕ → ℝ} {τ : ℝ} {x : Space d}

theorem walk_weak (hd : dimensions d) (ha : ∀ m, short (axes d) (a m))
    (hw : ∀ m, Walk (a m) (t m) (i m) (k m) (w m)) (h : Tendsto R atTop atTop)
    (g : Tendsto (fun m => age (a m) (t m) (i m) (k m) / (R m)^2) atTop (𝓝 τ))
    (hi : Tendsto (fun m => position (R m) (i m)) atTop (𝓝 x)) (ht : 0 ≤ τ) :
    Tendsto (fun m => endpoint (w m) (R m)) atTop (𝓝 ⟨gaussian x τ,inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro ξ
  have z (θ : ℝ) : Tendsto (fun m => Fourier ξ (R m) θ (i m)) atTop (𝓝 (cos (⟪x,ξ⟫_ℝ+θ))) := by
    simp only [Fourier,← product_wave]
    exact (continuous_cos.tendsto _).comp ((hi.inner tendsto_const_nhds).add_const θ)

  have f := walk_fourier hd ha hw h g ξ (fun _ => 0) (z 0)
  have u := walk_fourier hd ha hw h g ξ (fun _ => -π/2) (z (-π/2))
  have l := ((Complex.continuous_ofReal.tendsto _).comp f).add
    (((Complex.continuous_ofReal.tendsto _).comp u).mul_const Complex.I)
  simp only [endpoints]
  convert! l using 2
  change charFun (gaussian x τ) ξ = _
  rw [gaussian_char x ξ ht,Complex.exp_ofReal_mul_I]
  simp only [neg_div,← sub_eq_add_neg,cos_sub_pi_div_two,add_zero,Complex.ofReal_mul]
  ring

theorem walk_temperature (hd : dimensions d) (ha : ∀ m, short (axes d) (a m))
    (hw : ∀ m, Walk (a m) (t m) (i m) (k m) (w m)) (h : Tendsto R atTop atTop)
    (g : Tendsto (fun m => age (a m) (t m) (i m) (k m) / (R m)^2) atTop (𝓝 τ))
    (hi : Tendsto (fun m => position (R m) (i m)) atTop (𝓝 x)) (ht : 0 ≤ τ)
    (T : BoundedContinuousFunction (Space d) ℝ) :
    Tendsto (fun m => (w m).val (fun z => T (position (R m) z.1))) atTop (𝓝 (theta T x τ)) := by
  have e := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (walk_weak hd ha hw h g hi ht) T
  simpa only [endpoint,ProbabilityMeasure.coe_mk,Tree.integral,theta] using e

end PureHeat.Lattice
