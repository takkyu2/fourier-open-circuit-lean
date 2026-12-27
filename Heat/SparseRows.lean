module

public import Heat.Residue

/-! Bound by the number of intersecting translates in each covariance row. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : I → Ω → ℝ} {B : ℝ} {n : ℕ}

theorem row_est [Fintype I] (k : 0 ≤ B) (h : ∀ i, MemLp (g i) 2 μ)
    (a : ∀ i, ms μ (g i) ≤ B)
    (q : ∀ i, ∃ s : Finset I, s.card ≤ n ∧ ∀ j, j ∉ s → cov μ (g i) (g j) = 0) :
    ms μ (totalOf g) ≤ Fintype.card I * ((n:ℝ)*B) := by
  have r (i : I) : cov μ (g i) (totalOf g) ≤ (n:ℝ)*B := by
    obtain ⟨s,hs,z⟩ := q i
    unfold totalOf
    rw [cov_sum_right univ (h i) (fun j _ => h j),← sum_subset (subset_univ s)
      (show ∀ j ∈ univ, j ∉ s → cov μ (g i) (g j) = 0 from fun j _ => z j)]
    have t (j) (_ : j ∈ s) : cov μ (g i) (g j) ≤ B := by
      apply le_of_sq_le_sq _ k
      rw [sq B]
      exact (cov_sq (h i) (h j)).trans (mul_le_mul (a i) (a j) (ms_pos _ _) k)
    refine (sum_le_sum t).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) k
  have p : MemLp (totalOf g) 2 μ := memLp_finsetSum univ (fun i _ => h i)
  rw [← cov_self]
  calc
    _ = ∑ i, cov μ (g i) (totalOf g) := cov_sum_left univ (fun i _ => h i) p
    _ ≤ _ := by simpa using sum_le_sum (s:=univ) (fun i _ => r i)

end PureHeat.Charges
