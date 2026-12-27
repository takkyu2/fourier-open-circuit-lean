module

public import Heat.LocalBounds

/-! Variance from row sums of the covariance matrix, without an independence assumption. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {K : ℝ} {g : I → Ω → ℝ}

theorem quadratic (c : I → ℝ) (G : I → I → ℝ) (hs : ∀ i j, G i j = G j i)
    (hr : ∀ i, ∑ j, |G i j| ≤ K) :
    ∑ i, ∑ j, c i * (c j * G i j) ≤ K * ∑ i, (c i)^2 := by
  let u (i j) := c i^2*|G i j|
  have a : ∑ i, ∑ j, u i j ≤ K * ∑ i, (c i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold u
    rw [← mul_sum,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have b := a
  rw [sum_comm] at b
  have z (i j : I) : 2*(c i*(c j*G i j)) ≤ u i j + u j i := by
    unfold u
    rw [hs j i]
    by_cases h : 0 ≤ G i j
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg (sq_nonneg (c i - c j)) h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c i + c j)) (le_of_not_ge h)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [mul_sum,two_mul]
  apply le_trans _ (add_le_add a b)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j _ => z i j

theorem cc_abs {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (a : ms μ f ≤ K) (b : ms μ g ≤ K) : |cc μ f g| ≤ K := by
  have q := cc_le hf hg
  have p := mul_le_mul ((var_le hf).trans a) ((var_le hg).trans b) (ms_pos _ _)
    ((ms_pos _ _).trans a)
  nlinarith [sq_abs (cc μ f g),abs_nonneg (cc μ f g),(ms_pos _ _).trans a]

theorem centered_sum (c : I → ℝ) (hl : ∀ i, MemLp (g i) 2 μ) :
    center μ (fun z => ∑ i, c i*g i z) = fun z => ∑ i, c i*center μ (g i) z := by
  rw [center_sum (F:=fun i z => c i * g i z) univ (fun i _ => (hl i).const_mul (c i))]
  simp only [center_scale]

theorem linear_variance (c : I → ℝ) (hl : ∀ i, MemLp (g i) 2 μ)
    (hr : ∀ i, ∑ j, |cc μ (g i) (g j)| ≤ K) :
    var μ (fun z => ∑ i, c i*g i z) ≤ K * ∑ i, (c i)^2 := by
  let f (i : I) (z : Ω) := c i * center μ (g i) z
  have h (i : I) (_ : i ∈ univ) : MemLp (f i) 2 μ := (centered_lp (hl i)).const_mul _
  unfold var
  rw [centered_sum c hl,← cov_self]
  change cov μ (fun z => ∑ i, f i z) (fun z => ∑ i, f i z) ≤ _
  rw [cov_sum_left univ h (memLp_finsetSum univ h)]
  refine le_trans (le_of_eq ?_) (quadratic c (fun i j => cc μ (g i) (g j))
    (fun _ _ => cov_symm ..) hr)
  apply sum_congr rfl
  intro i hi
  rw [cov_sum_right univ (h i hi) h]
  simp only [f,cov_mul_left,cov_mul_right,cc]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

end PureHeat.Gibbs
