module

public import Heat.Unfold

/-! Exact moments as Bochner integrals on the actual Gibbs section. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gate

open Grid ProbabilityTheory
open scoped ENNReal

variable {p : Pair} {T : ℝ}

theorem kernel_integral (hp : fuel p) (f : ℝ → ℝ) (hf : Integrable (fun q => f q.1) (kernel p)) :
    HasSum (level p.1 p.2 f) (∫ q, f q.1 ∂kernel p) := by
  refine (hasSum_integral_measure (μ := atom p) hf).sigma ?_
  intro r
  let h := mesh r (p.1+p.2)
  let g := fun k => Row.length r (width p r) (cell p.1 h) k * f (point p.1 h k)
  have eq (k : Fin (width p r)) :
      (∫ q, f q.1 ∂atom p ⟨r,k⟩) = g k := by
    rw [atom,integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal (label_patch hp ⟨r,k⟩).width.1.le,smul_eq_mul]
    rfl
  simp only [eq]
  rw [show level p.1 p.2 f r = ∑ k ∈ range (width p r), g k by rfl,
    ← Fin.sum_univ_eq_sum_range]
  exact hasSum_fintype _

theorem kernel_int (hp : fuel p) (n : ℕ) :
    Integrable (fun q => q.1 ^ n) (kernel p) := by
  have := kernel_prob hp
  apply Integrable.of_bound (by fun_prop) ((p.1+p.2)^n)
  filter_upwards [kernel_support hp] with q h
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1.1.le _)]
  exact pow_le_pow_left₀ h.1.1.le (by linarith [h.1.2.1,h.2]) _

theorem kernel_mean (hp : fuel p) :
    (∫ q, q.1 ∂kernel p) = (p.1+p.2)/2 :=
  (kernel_integral hp (fun x => x) (by simpa using kernel_int hp 1)).unique (Grid.mean hp.1 hp.2.1)

theorem kernel_square (hp : fuel p) :
    (∫ q, q.1^2 ∂kernel p) = (p.1+p.2)^2/3 :=
  (kernel_integral hp (fun x => x^2) (kernel_int hp 2)).unique (Grid.moment hp.1 hp.2.1)

theorem roll_pow (hp : fuel p) (n : ℕ) :
    (∫ u, (roll p u).1.1 ^ n ∂coin) = ∫ q, q.1 ^ n ∂kernel p := by
  rw [← (draw_law hp).map_eq,integral_map (measurable_roll p).fst.aemeasurable (by fun_prop)]

theorem scatter_moments (hp : fuel p) {v : ℝ} (hv : v ∈ unit) :
    (∫ u, (scatter (p,u,v)).1.1 ∂coin) = (p.1+p.2)/2 ∧
    (∫ u, (scatter (p,u,v)).1.1 ^ 2 ∂coin) = (p.1+p.2)^2/3 := by
  have e (n : ℕ) : (∫ u, (scatter (p,u,v)).1.1 ^ n ∂coin) = ∫ q, q.1 ^ n ∂kernel p := by
    rw [← roll_pow hp]
    apply integral_congr_ae
    filter_upwards [ae_seed] with u hu
    have h := congrArg (fun q : Pair × ℝ => q.1.1) (roll_actual hp hu.1 hu.2 hv)
    exact congrArg (fun x => x^n) h
  exact ⟨by simpa only [pow_one,kernel_mean hp] using e 1, (e 2).trans (kernel_square hp)⟩

theorem law_power (ht : 0 < T) (n : ℕ) :
    (∫ x, x^n ∂law T) = n.factorial * T^n := by
  have a := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0:ℝ) < (n:ℝ)+1 by positivity) (inv_pos.mpr ht)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial,one_div,inv_inv,
    Real.rpow_add_one ht.ne', Real.rpow_natCast] at a
  simp only [Real.rpow_natCast] at a
  rw [law_eq,integral_withDensity_eq_integral_toReal_smul (pdf_meas _)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x, (Set.Ici 0).indicator (fun t => T⁻¹ * (t^n * Real.exp (-(T⁻¹*t)))) x := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      by_cases hx : 0 ≤ x
      · rw [Set.indicator_of_mem hx,exponentialPDF_of_nonneg hx,
          ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
        ring
      · rw [Set.indicator_of_notMem hx,exponentialPDF_of_neg (lt_of_not_ge hx),
          ENNReal.toReal_zero,zero_smul]
    _ = _ := by
      rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
        integral_const_mul,a]
      field_simp

theorem law_int (ht : 0 < T) (n : ℕ) : Integrable (fun x => x^n) (law T) := by
  by_contra h
  have e := law_power ht n
  rw [integral_undef h] at e
  exact (by positivity : (0 : ℝ) < n.factorial * T^n).ne e

theorem law_one (ht : 0 < T) : (∫ x, x ∂law T) = T := by
  simpa using law_power ht 1

theorem law_two (ht : 0 < T) : (∫ x, x^2 ∂law T) = 2 * T^2 := by
  simpa [Nat.factorial] using law_power ht 2

end PureHeat.Gate
