module

public import Heat.Specification

/-! Signed moments of a dyadic row. The column basis is 1, D, Q with
D = 2k + 1 - N and Q = 3D² - (N² - 1). This avoids a coordinate
choice for an abstract Euclidean projection. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Row

/- `Row.w` is defined in Heat.Specification.
The dyadic level is counted from n₀ = 12. -/

theorem length_symm (r N j k : ℕ) : length r N j k = length r N k j := by
  unfold length C
  ring

theorem alt_eq (k : ℕ) : alt k = if k % 2 = 0 then 1 else -1 := by
  simp only [alt, neg_one_pow_eq_ite, Nat.even_iff]

private theorem sum1 (N : ℕ) :
    ∑ k ∈ range N, (k : ℝ) = N * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem sum2 (N : ℕ) :
    ∑ k ∈ range N, (k : ℝ)^2 = N * ((N : ℝ) - 1) * (2*N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem sum3 (N : ℕ) :
    ∑ k ∈ range N, (k : ℝ)^3 = N^2 * ((N : ℝ) - 1)^2 / 4 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem sum4 (N : ℕ) :
    ∑ k ∈ range N, (k : ℝ)^4 =
      N * ((N : ℝ) - 1) * (2*N - 1) * (3*N^2 - 3*N - 1) / 30 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem a0 (N : ℕ) : ∑ k ∈ range N, alt k = bias N := by
  induction N with
  | zero => simp [bias]
  | succ n ih =>
    rw [sum_range_succ, ih, alt_eq, bias, bias]
    split_ifs <;> first | omega | norm_num

private theorem a1 (N : ℕ) :
    ∑ k ∈ range N, alt k * k = (bias N * 2 - 1) * (N - bias N) / 2 := by
  induction N with
  | zero => simp [bias]
  | succ n ih =>
    rw [sum_range_succ, ih, alt_eq, bias, bias]
    push_cast
    split_ifs <;> first | omega | ring

private theorem a2 (N : ℕ) :
    ∑ k ∈ range N, alt k * (k : ℝ)^2 =
      (bias N * 2 - 1) * N * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp [bias]
  | succ n ih =>
    rw [sum_range_succ, ih, alt_eq, bias, bias]
    push_cast
    split_ifs <;> first | omega | ring

theorem sumD (N : ℕ) : ∑ k ∈ range N, D N k = 0 := by
  unfold D
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum1]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

theorem sumDD (N : ℕ) : ∑ k ∈ range N, D N k * D N k = N * ((N : ℝ)^2 - 1) / 3 := by
  have eq (k : ℕ) : D N k * D N k = 4 * (k : ℝ)^2 +
      (4 - 4*(N : ℝ))*k + (1 - (N : ℝ))^2 := by unfold D; ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum1, sum2]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

theorem sumQ (N : ℕ) : ∑ k ∈ range N, Q N k = 0 := by
  simp_rw [Q, pow_two (D _ _)]
  rw [sum_sub_distrib, ← mul_sum, sumDD]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

private theorem sumCube (N : ℕ) : ∑ k ∈ range N, D N k ^ 3 = 0 := by
  have eq (k : ℕ) : D N k^3 = 8 * (k : ℝ)^3 + 12 * (1 - (N : ℝ)) * (k : ℝ)^2 +
      6 * (1 - (N : ℝ))^2 * k + (1 - (N : ℝ))^3 := by unfold D; ring
  simp_rw [eq]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, sum1, sum2, sum3]
  ring

theorem sumDQ (N : ℕ) : ∑ k ∈ range N, D N k * Q N k = 0 := by
  have eq (k : ℕ) : D N k * Q N k = 3 * D N k^3 - D N k * ((N : ℝ)^2 - 1) := by
    unfold Q
    ring
  simp_rw [eq]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, sumCube, sumD]
  ring

theorem sumQD (N : ℕ) : ∑ k ∈ range N, Q N k * D N k = 0 := by
  simpa only [mul_comm (Q N _) (D N _)] using sumDQ N

private theorem sumFourth (N : ℕ) : ∑ k ∈ range N, D N k ^ 4 =
    N * ((N : ℝ)^2 - 1) * (3*N^2 - 7) / 15 := by
  have eq (k : ℕ) : D N k^4 = 16 * (k : ℝ)^4 + 32 * (1 - (N : ℝ)) * (k : ℝ)^3 +
      24 * (1 - (N : ℝ))^2 * (k : ℝ)^2 + 8 * (1 - (N : ℝ))^3 * k +
      (1 - (N : ℝ))^4 := by unfold D; ring
  simp_rw [eq]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    sum1, sum2, sum3, sum4]
  ring

theorem sumQQ (N : ℕ) : ∑ k ∈ range N, Q N k * Q N k =
    4 * N * ((N : ℝ)^2 - 1) * ((N : ℝ)^2 - 4) / 5 := by
  have eq (k : ℕ) : Q N k * Q N k =
      9 * D N k^4 - 6 * ((N : ℝ)^2 - 1) * (D N k * D N k) +
      ((N : ℝ)^2 - 1)^2 := by unfold Q; ring
  simp_rw [eq]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sumDD, sumFourth]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

theorem sumV (N : ℕ) (hN : 0 < N) : ∑ k ∈ range N, v N k = 0 := by
  simp only [v, sum_sub_distrib, a0, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

theorem sumVD (N : ℕ) : ∑ k ∈ range N, v N k * D N k =
    if N % 2 = 0 then -(N : ℝ) else 0 := by
  have eq (k : ℕ) : alt k * D N k = 2 * (alt k * k) + (1 - (N : ℝ)) * alt k := by
    unfold D; ring
  simp_rw [v, sub_mul, eq]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sumD, a1, a0]
  unfold bias
  split <;> ring

theorem sumVQ (N : ℕ) : ∑ k ∈ range N, v N k * Q N k =
    if N % 2 = 0 then 0 else 2 * ((N : ℝ)^2 - 1) := by
  have eq (k : ℕ) : alt k * Q N k = 12 * (alt k * (k : ℝ)^2) +
      12 * (1 - (N : ℝ)) * (alt k * k) +
      (3 * (1 - (N : ℝ))^2 - ((N : ℝ)^2 - 1)) * alt k := by
    unfold Q D; ring
  simp_rw [v, sub_mul, eq]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum, sumQ, a2, a1, a0]
  unfold bias
  split <;> ring

theorem sumZ (N : ℕ) : ∑ k ∈ range N, z N k = 0 := by
  by_cases h : N % 2 = 0 <;>
    simp [z, h, ← sum_div, ← mul_sum, sumD, sumQ]

theorem sumZD (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ range N, z N k * D N k = ∑ k ∈ range N, v N k * D N k := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ)^2 - 1 ≠ 0 := by nlinarith
  rw [sumVD]
  by_cases h : N % 2 = 0 <;>
    simp only [z, h, ite_true, ite_false, div_mul_eq_mul_div, mul_assoc,
      ← sum_div, ← mul_sum, sumDD, sumQD] <;> field_simp
  ring

theorem sumZQ (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ range N, z N k * Q N k = ∑ k ∈ range N, v N k * Q N k := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N : ℝ)^2 - 4 ≠ 0 := by nlinarith
  have h0 : (N : ℝ) ≠ 0 := by linarith
  rw [sumVQ]
  by_cases h : N % 2 = 0 <;>
    simp only [z, h, ite_true, ite_false, div_mul_eq_mul_div, mul_assoc,
      ← sum_div, ← mul_sum, sumDQ, sumQQ] <;> field_simp <;> ring

theorem sumLength (r N j : ℕ) (hN : 0 < N) : ∑ k ∈ range N, length r N j k = w r := by
  simp only [length, C, sum_add_distrib, ← mul_sum, ← sum_div, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul, sumZ, sumV N hN]
  simp [Nat.ne_of_gt hN]

theorem on_centered (r N j : ℕ) (f : ℕ → ℝ) (hf : ∑ k ∈ range N, f k = 0)
    (hz : ∑ k ∈ range N, z N k * f k = ∑ k ∈ range N, v N k * f k) :
    ∑ k ∈ range N, length r N j k * f k =
      -(1 - 2 * w r) * v N j * (∑ k ∈ range N, v N k * f k) / size N := by
  simp only [length, C, add_mul, mul_assoc, div_mul_eq_mul_div, sub_mul,
    sum_add_distrib, ← mul_sum, ← sum_div, sum_sub_distrib, hz, hf]
  ring

end PureHeat.Row
