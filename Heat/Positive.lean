module

public import Heat.Weights

/-! Uniform bounds on all dyadic rows. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Row

theorem positive_w (r : ℕ) : 0 < w r := by unfold w; positivity

theorem w_le (r : ℕ) : 2 * w r ≤ 1 := by
  unfold w
  linarith [pow_le_one₀ (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 ≤ 1 by norm_num) (n := r)]

variable {N j k r : ℕ}

theorem bound_size (hN : 4096 ≤ N) : (N : ℝ) / 2 ≤ size N := by
  have hn : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : bias N ≤ 1 := by unfold bias; split <;> norm_num
  unfold size
  have : bias N / (N : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < N)]
    linarith
  linarith

theorem bound_v (hN : 4096 ≤ N) (j : ℕ) : |v N j| ≤ 2 := by
  have hn : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : 0 ≤ bias N ∧ bias N ≤ 1 := by unfold bias; split <;> norm_num
  have : bias N / (N : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < N)]
    linarith [hb.2]
  have : 0 ≤ bias N / (N : ℝ) := div_nonneg hb.1 (by positivity)
  rw [v, alt_eq, abs_le]
  split <;> constructor <;> linarith

theorem bound_z (hN : 4096 ≤ N) (hj : j < N) : |z N j| ≤ 12 / (N : ℝ) := by
  have hn : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := by linarith
  have hj'' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hd : |D N j| ≤ N := by
    rw [D, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq : |Q N j| ≤ 3 * (N : ℝ)^2 := by
    rw [Q, abs_le]
    have hs := sq_le_sq.mpr (hd.trans (le_abs_self _))
    constructor <;> nlinarith [sq_nonneg (D N j)]
  unfold z
  split
  · have h1 : 0 < (N : ℝ)^2 - 1 := by nlinarith
    rw [abs_div, abs_mul, abs_of_pos h1, div_le_div_iff₀ h1 h0]
    norm_num
    nlinarith
  · have h2 : 0 < (N : ℝ)^2 - 4 := by nlinarith
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) * ((N : ℝ)^2 - 4))]
    norm_num
    field_simp
    nlinarith

theorem bound_C (hN : 4096 ≤ N) (hj : j < N) (hk : k < N) : |C N j k| ≤ 256 / (N : ℝ)^2 := by
  have hn : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := by linarith
  have hs := bound_size hN
  have hz := bound_z hN hj
  have hz' := bound_z hN hk
  have hv := bound_v hN j
  have hv' := bound_v hN k
  rw [C, abs_div, abs_of_pos (by linarith : 0 < size N)]
  have num : |z N j * z N k - v N j * z N k - z N j * v N k| ≤
      12 / (N : ℝ) * (12 / N) + 2 * (12 / N) + 12 / N * 2 := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; gcongr
    · rw [abs_mul]; gcongr
    · rw [abs_mul]; gcongr
  calc
    _ ≤ (12 / (N : ℝ) * (12 / N) + 2 * (12 / N) + 12 / N * 2) / (N/2) := by gcongr
    _ ≤ _ := by field_simp; linarith

theorem length_bounds (hN : 4096 ≤ N) (hw : 2048 ≤ N * w r)
    (hj : j < N) (hk : k < N) :
    7 * w r / (8 * N) ≤ length r N j k ∧ length r N j k ≤ 9 * w r / (8 * N) := by
  have hn : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := by linarith
  have hc : |(1 - 2 * w r) * C N j k| ≤ w r / (8 * N) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (w_le r))]
    calc
      _ ≤ 1 * (256 / (N : ℝ)^2) := by
        apply mul_le_mul _ (bound_C hN hj hk) (abs_nonneg _) zero_le_one
        linarith [positive_w r]
      _ ≤ _ := by field_simp; linarith
  rw [abs_le] at hc
  unfold length
  constructor <;> field_simp at hc ⊢ <;> linarith

theorem good_length (hN : 4096 ≤ N) (hw : 2048 ≤ N * w r)
    (hj : j < N) (hk : k < N) : 0 < length r N j k ∧ length r N j k < 1/2 := by
  have hn : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := by linarith
  have hp := positive_w r
  obtain ⟨lo,hi⟩ := length_bounds hN hw hj hk
  exact ⟨lt_of_lt_of_le (by positivity) lo,lt_of_le_of_lt hi (by field_simp; linarith [w_le r])⟩

end PureHeat.Row
