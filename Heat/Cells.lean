module

public import Heat.Uniform

/-! Uniform quadrature with a final incomplete cell and no interchange of volume and time. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open intervalIntegral
variable {S τ ε M : ℝ}

def blocks (S τ : ℝ) := ⌊S*τ⌋₊

theorem cells (hs : 0 < S) (ht : 0 ≤ τ) :
    (blocks S τ:ℝ)/S ≤ τ ∧ τ - (blocks S τ:ℝ)/S ≤ 1/S := by
  have h := Nat.floor_le (mul_nonneg hs.le ht)
  have g := Nat.lt_floor_add_one (S*τ)
  unfold blocks
  constructor
  · exact (div_le_iff₀ hs).mpr (h.trans_eq (mul_comm ..))
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hs]
    linarith

theorem time_cell (hs : 0 < S) (ht : 0 ≤ τ) {n : ℕ} (hn : n ∈ range (blocks S τ))
    {s : ℝ} (h : s ∈ Set.Icc ((n:ℝ)/S) ((n+1:ℝ)/S)) :
    s ∈ Set.Icc 0 τ ∧ n ≤ S*s ∧ S*s ≤ n+1 := by
  have f : ((n:ℝ)+1) ≤ blocks S τ := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hn)
  refine ⟨⟨le_trans (by positivity) h.1,h.2.trans ?_⟩,?_,?_⟩
  · exact (div_le_div_of_nonneg_right f hs.le).trans (cells hs ht).1
  · rw [mul_comm];exact (div_le_iff₀ hs).mp h.1
  · rw [mul_comm];exact (le_div_iff₀ hs).mp h.2

theorem quadrature (hs : 0 < S) (ht : 0 ≤ τ) (he : 0 ≤ ε) (hm : 0 ≤ M)
    (f : ℕ → ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hb : ∀ s, |g s| ≤ M)
    (hc : ∀ n ∈ range (blocks S τ), ∀ s ∈ Set.Icc 0 τ, (n:ℝ) ≤ S*s → S*s ≤ n+1 →
      |f n - g s| ≤ ε) :
    |(∑ n ∈ range (blocks S τ), f n)/S - ∫ s in (0:ℝ)..τ, g s| ≤ ε*τ + M/S := by
  let N := blocks S τ
  let w (n : ℕ) := (n:ℝ)/S
  have h (n : ℕ) (hn : n ∈ range N) :
      |f n / S - ∫ s in w n..w (n+1), g s| ≤ ε/S := by
    have a : w n ≤ w (n+1) := by unfold w; gcongr;omega
    have l : w (n+1) - w n = 1/S := by unfold w;push_cast;ring
    have z : f n / S = ∫ _ : ℝ in w n..w (n+1), f n := by
      rw [intervalIntegral.integral_const,smul_eq_mul,l];ring
    rw [z,← intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε) ?_)
    · rw [abs_of_nonneg (sub_nonneg.mpr a),l];exact le_of_eq (by ring)
    · intro s hz
      rw [Set.uIoc_of_le a] at hz
      have q := time_cell hs ht hn (s:=s) (by
        have d := Set.Ioc_subset_Icc_self hz;unfold w at d;push_cast at d;exact d)
      rw [Real.norm_eq_abs]
      exact hc _ hn s q.1 q.2.1 q.2.2
  have c : |(∑ n ∈ range N, f n)/S - ∫ s in (0:ℝ)..w N, g s| ≤ ε*τ := by
    have l := sum_integral_adjacent_intervals (a:=w) (n:=N) (μ:=volume)
      (fun _ _ => hg.intervalIntegrable _ _)
    rw [show w 0 = 0 by simp [w]] at l
    rw [← l,sum_div,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
    simp only [sum_const,card_range,nsmul_eq_mul]
    exact le_trans (le_of_eq (show (N:ℝ)*(ε/S) = ε*(N/S) by ring))
      (mul_le_mul_of_nonneg_left (cells hs ht).1 he)
  have g' : |∫ s in w N..τ, g s| ≤ M/S := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M)
      (fun s _ => by rw [Real.norm_eq_abs];exact hb s)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (cells hs ht).1)]
    exact (mul_le_mul_of_nonneg_left (cells hs ht).2 hm).trans_eq (by ring)
  rw [← integral_add_adjacent_intervals (hg.intervalIntegrable 0 (w N)) (hg.intervalIntegrable _ τ),
    ← sub_sub]
  exact (abs_sub _ _).trans (add_le_add c g')

end PureHeat.Lattice
