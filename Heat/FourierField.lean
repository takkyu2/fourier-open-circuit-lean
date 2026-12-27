module

public import Heat.GlobalHeat

/-! Integrated spatial derivatives up to the initial time, for bounded Lipschitz data. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Real
open scoped InnerProductSpace
variable {d : ℕ} {τ : ℝ}

variable {T : Temperature d} {K : ℝ}

theorem SlopeBound.heat (hT : SlopeBound T K) (x y : Space d) (τ : ℝ) :
    |theta T x τ-theta T y τ| ≤ K*‖x-y‖ := by
  let F (x z : Space d) := T (x + sqrt (τ/2) • z)
  have l (x : Space d) : Integrable (F x) (ProbabilityTheory.stdGaussian (Space d)) :=
    (integrable_const ‖T‖).mono' (by unfold F;fun_prop) (ae_of_all _ fun _ => T.norm_coe_le_norm _)
  rw [gaussian_formula T.continuous,gaussian_formula T.continuous]
  change |(∫ z, F x z ∂ProbabilityTheory.stdGaussian (Space d)) -
    ∫ z, F y z ∂ProbabilityTheory.stdGaussian (Space d)| ≤ _
  rw [← integral_sub (l x) (l y),← Real.norm_eq_abs]
  have p (z) : ‖F x z - F y z‖ ≤ K*‖x-y‖ := by
    rw [Real.norm_eq_abs]
    simpa only [F,add_sub_add_right_eq_sub] using
      hT (x + sqrt (τ/2) • z) (y + sqrt (τ/2) • z)
  simpa using norm_integral_le_of_norm_le_const (μ:=ProbabilityTheory.stdGaussian (Space d))
    (f:=fun z => F x z - F y z) (ae_of_all _ p)

theorem grad_cont (T : Temperature d) (ht : 0 < τ) (j : Fin d) :
    Continuous (fun x => gradT T x τ j) := by
  simp only [global_grad T ht]
  exact (kx_mod j).cont T ht (kx_cont j τ)

theorem grad_meas (T : Temperature d) (x : Space d) (j : Fin d) :
    Measurable (fun s => gradT T x s j) := by
  have z : Continuous (Function.uncurry (fun s r => theta T (bumpAt j x r) s)) :=
    (continuous_theta T).comp (((bump_cont j x).comp continuous_snd).prodMk continuous_fst)
  exact (measurable_deriv_with_param z).comp (measurable_id.prodMk (measurable_const (a:=(0:ℝ))))

theorem grad_bound (hT : SlopeBound T K) (ht : 0 < τ)
    (x : Space d) (j : Fin d) : ‖gradT T x τ j‖ ≤ K := by
  have g := (global_slope T ht x j 0).tendsto_slope_zero_right.norm
  rw [bump_zero] at g
  apply le_of_tendsto g
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  rw [norm_smul,Real.norm_eq_abs,abs_inv,Real.norm_eq_abs]
  have z := hT.heat (bumpAt j x (0+r)) (bumpAt j x 0) τ
  rw [bump_dist,zero_add,sub_zero] at z
  simp only [zero_add,bump_zero] at z ⊢
  exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ |r|⁻¹)).trans_eq (by field_simp)

theorem continuous_Vgrad (hT : SlopeBound T K) (ht : 0 ≤ τ)
    (j : Fin d) : Continuous (Vgrad T τ j) := by
  unfold Vgrad
  simp only [intervalIntegral.integral_of_le ht]
  refine continuous_of_dominated (bound:=fun _ => K)
    (fun x => (grad_meas T x j).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact grad_bound hT hs.1 x j
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact grad_cont T hs.1 j

theorem V_deriv (hT : SlopeBound T K) (ht : 0 ≤ τ)
    (j : Fin d) (x : Space d) :
    HasDerivAt (fun u => V T τ (bumpAt j x u)) (Vgrad T τ j x) 0 := by
  have c (r) : Continuous (theta T (bumpAt j x r)) :=
    (continuous_theta T).comp (continuous_const.prodMk continuous_id)
  have h₀ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r s => theta T (bumpAt j x r) s)
    (F':=fun r s => gradT T (bumpAt j x r) s j)
    (μ:=volume.restrict (Set.Ioc 0 τ)) (bound:=fun _ => K)
    (show Set.univ ∈ 𝓝 (0:ℝ) from univ_mem)
    (Eventually.of_forall fun r => (c r).aestronglyMeasurable)
    ((c 0).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (grad_meas T _ j).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs r _
      exact grad_bound hT hs.1 _ j)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs r _
      exact global_slope T hs.1 x j r)).2
  simpa only [bump_zero,V,Vgrad,intervalIntegral.integral_of_le ht] using h₀

theorem V_quotient (hT : SlopeBound T K) (ht : 0 ≤ τ)
    (j : Fin d) (x : Space d) :
    Tendsto (fun r => (V T τ (bumpAt j x r)-V T τ x)/r) (𝓝[>] 0)
      (𝓝 (Vgrad T τ j x)) := by
  simpa only [smul_eq_mul,zero_add,bump_zero,← div_eq_inv_mul] using
    (V_deriv hT ht j x).tendsto_slope_zero_right

end PureHeat.Lattice
