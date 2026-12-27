module

public import Heat.KernelEnvelope

/-! A common integrable Gaussian majorant on bounded translations and compact time windows. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Real
variable {d : ℕ} {B t D : ℝ}

theorem exp_decay (hb : 0 < B) (ht : 0 < t) (htb : t ≤ B)
    {x : Space d} (hx : ‖x‖ ≤ D) (y : Space d) :
    (1+‖y-x‖^2) * exp (-(1/t)*‖y-x‖^2) ≤
      (1+2*B)*exp (D^2/(2*B))*exp (-(1/(4*B))*‖y‖^2) := by
  have a : ‖y‖^2 ≤ 2*‖y-x‖^2 + 2*D^2 := by
    have step : ‖y‖ ≤ ‖y-x‖ + D := by linarith [norm_sub_norm_le y x]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) step 2,sq_nonneg (‖y-x‖ - D)]
  have b : 1+‖y-x‖^2 ≤ (1+2*B) * exp (‖y-x‖^2/(2*B)) := by
    have p := mul_le_mul_of_nonneg_left (add_one_le_exp (‖y-x‖^2/(2*B))) (by positivity : 0 ≤ 2*B)
    rw [mul_add,mul_div_cancel₀ _ (by positivity)] at p
    have u := add_one_le_exp (‖y-x‖^2/(2*B))
    nlinarith [show 0 ≤ ‖y-x‖^2/(2*B) by positivity]
  apply (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans
  rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have h : 1/B ≤ 1/t := one_div_le_one_div_of_le ht htb
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (neg_le_neg h)
    (sq_nonneg ‖y-x‖))).trans
  field_simp
  linarith


variable {τ : ℝ} {G : ℝ → Space d → ℝ}

theorem Moderate.dominates (hG : Moderate G) (T : Temperature d) (ht : 0 < τ) (D : ℝ) :
    ∃ f : Space d → ℝ, Integrable f ∧
      ∀ u ∈ Set.Icc (τ/2) (τ+1), ∀ x : Space d, ‖x‖ ≤ D →
        ∀ y, ‖G u (y-x)*T y‖ ≤ f y := by
  let B := τ+1
  have hb : 0 < B := by unfold B;positivity
  have cont : ContinuousOn (fun r => gaussianBudget d r * factor d r) (Set.Icc (τ/2) B) := by
    intro r hr
    have p : 0 < r := by linarith [hr.1]
    apply ContinuousAt.continuousWithinAt
    unfold gaussianBudget factor
    fun_prop (disch:=positivity)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  let g := fun y : Space d => exp (-(1/(4*B))*‖y‖^2)
  have hg : Integrable g := by
    have w := (kernel_integrable d (show 0 < 4*B by positivity)).const_mul (factor d (4*B))⁻¹
    simp only [kernel,← mul_assoc,inv_mul_cancel₀ (factor_pos d (by positivity : 0 < 4*B)).ne',
      one_mul] at w
    exact w
  refine ⟨_,(((hg.const_mul ((1+2*B)*exp (D^2/(2*B)))).const_mul M).mul_const ‖T‖),?_⟩
  intro r hr x hx y
  have p : 0 < r := by linarith [hr.1]
  rw [norm_mul,Real.norm_eq_abs]
  apply mul_le_mul _ (T.norm_coe_le_norm y) (norm_nonneg _) _
  · apply (hG r p (y-x)).trans
    rw [kernel,mul_mul_mul_comm]
    apply mul_le_mul ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM r hr)) (exp_decay hb p hr.2 hx y)
      (by positivity) ((norm_nonneg _).trans (hM r hr))
  · have hm := (norm_nonneg _).trans (hM r hr)
    unfold g
    positivity

end PureHeat.Lattice
