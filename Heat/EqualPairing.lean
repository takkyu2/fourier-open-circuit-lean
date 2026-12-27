module

public import Heat.MSE

/-! An elementary Bessel bound for a family of equal coefficients. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

variable {I Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {U : Ω → ℝ} {Y : I → Ω → ℝ} {v : ℝ}

/-- A constant pairing with infinitely many pairwise orthogonal vectors of norm
at most one must vanish. -/
theorem weak_zero {A : Set I} (a : A.Infinite) (q : MemLp U 2 μ)
    (p : ∀ i, MemLp (Y i) 2 μ) (b : ∀ i, ms μ (Y i) ≤ 1)
    (c : ∀ i j, i ≠ j → cov μ (Y i) (Y j) = 0)
    (h : ∀ i ∈ A, cov μ U (Y i) = v) : v = 0 := by
  by_contra d
  have z : 0 < v^2 := sq_pos_of_ne_zero d
  obtain ⟨n,k⟩ := exists_nat_gt (ms μ U / v^2)
  obtain ⟨K,u,w⟩ := a.exists_subset_card_eq n
  have m := ms_pos μ U
  have r := (div_lt_iff₀ z).mp k
  have e := cov_sq q (memLp_finsetSum K (fun i _ => p i))
  rw [cov_sum_right _ q (fun i _ => p i),
    ms_orthogonal _ (fun i _ => p i) (fun i _ j _ => c i j),
    sum_congr rfl (fun i hi => h _ (u hi)),sum_const,nsmul_eq_mul,w] at e
  have t : (∑ i ∈ K, ms μ (Y i)) ≤ (n:ℝ) := by
    have l := sum_le_sum (s:=K) (fun i _ => b i)
    simpa [w] using l
  have j := e.trans (mul_le_mul_of_nonneg_left t m)
  have npos : 0 < (n:ℝ) := (div_nonneg m z.le).trans_lt k
  nlinarith [mul_lt_mul_of_pos_left r npos]

end PureHeat.Ergodic
