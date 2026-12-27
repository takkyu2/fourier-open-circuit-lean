module

public import Heat.Grid

/-! From row sums to the distribution of one gate. For both moments
the mass already accumulated multiplies a difference of consecutive mesh averages. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Grid

open Row

def level (x y : ℝ) (f : ℝ → ℝ) (r : ℕ) : ℝ :=
  let h := mesh r (x+y)
  ∑ k ∈ range (count x y h), Row.length r (count x y h) (cell x h) k * f (point x h k)

variable {x y : ℝ}

theorem level_one (r : ℕ) (x y : ℝ) : level x y (fun _ => 1) r = w r := by
  simp only [level, mul_one]
  apply sumLength
  unfold count; omega

theorem level_first (hx : 0 < x) (hy : 0 < y) (r : ℕ) :
    level x y (fun t => t) r =
      let h := mesh r (x+y)
      w r * center x y h + (1 - 2*w r) * (center x y h - center x y (2*h)) := by
  let h := mesh r (x+y)
  have hN : 4096 ≤ count x y h := count_large hx hy r
  simp only [level, coordD x y, mul_add]
  rw [sum_add_distrib, ← sum_mul, sumLength _ _ _ (by unfold count; omega)]
  simp_rw [mul_left_comm (Row.length _ _ _ _) _ (D _ _)]
  rw [← mul_sum]
  unfold count at *
  rw [first _ _ _ hN, center_double]
  ring

theorem level_square (hx : 0 < x) (hy : 0 < y) (r : ℕ) :
    level x y (fun t => t^2) r =
      let h := mesh r (x+y)
      w r * square x y h + (1 - 2*w r) * (square x y h - square x y (2*h)) := by
  let h := mesh r (x+y)
  have hN : 4096 ≤ count x y h := count_large hx hy r
  simp only [level, coordQ x y, mul_add]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sumLength _ _ _ (by unfold count; omega)]
  simp_rw [mul_left_comm (Row.length _ _ _ _) _ (D _ _),
    mul_left_comm (Row.length _ _ _ _) _ (Q _ _)]
  rw [← mul_sum, ← mul_sum]
  unfold count at *
  rw [first _ _ _ hN, second _ _ _ hN, square_double]
  ring

theorem level_sum {f : ℕ → ℝ} {g : ℝ → ℝ} {a s : ℝ}
    (hf : ∀ i, 0 ≤ f i) (he : ∀ r : ℕ, f r = w r * g (mesh r s) +
      (1 - 2*w r) * (g (mesh r s) - g (2 * mesh r s)))
    (hl : Tendsto (fun r => g (mesh r s)) atTop (𝓝 a)) : HasSum f a := by
  have eq (r : ℕ) : ∑ i ∈ range (r+1), f i = (1 - w r) * g (mesh r s) := by
    induction r with
    | zero => rw [sum_range_one, he 0, w]; norm_num
    | succ r ih =>
      rw [sum_range_succ, ih, he (r+1), mesh_succ, w, w, pow_succ]
      ring
  have hw : Tendsto w atTop (𝓝 0) := by
    unfold w
    simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).div_const 2
  have hu := ((tendsto_const_nhds (x := (1:ℝ))).sub hw).mul hl
  have hp : Tendsto (fun r : ℕ => ∑ i ∈ range r, f i) atTop (𝓝 a) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [eq, sub_zero, one_mul] using hu
  exact (hasSum_iff_tendsto_nat_of_nonneg hf _).2 hp

theorem point_bounds (hx : 0 ≤ x) (hy : 0 ≤ y) {h : ℝ} (hh : 0 < h)
    {k : ℕ} (hk : k < count x y h) : 0 ≤ point x h k ∧ point x h k ≤ x + y := by
  have kt : (k : ℝ) ≤ cell x h + (cell y h : ℝ) := by
    unfold count at hk
    exact_mod_cast Nat.le_of_lt_succ hk
  unfold point delta
  constructor
  · nlinarith [(cell_spec hx hh).1, Nat.cast_nonneg (α := ℝ) k]
  · nlinarith [(cell_spec hy hh).1]

theorem level_nonneg (hx : 0 < x) (hy : 0 < y) (f : ℝ → ℝ)
    (hf : ∀ z ∈ Set.Icc 0 (x+y), 0 ≤ f z) (r : ℕ) : 0 ≤ level x y f r := by
  apply sum_nonneg
  intro k hk
  exact mul_nonneg (length_good hx hy r (mem_range.mp hk)).1.le
    (hf _ (point_bounds hx.le hy.le (mesh_pos r _) (mem_range.mp hk)))

theorem mass (x y : ℝ) : HasSum (level x y (fun _ => 1)) 1 := by
  simp_rw [show level x y (fun _ => 1) = w from funext fun r => level_one r x y]
  unfold w
  simpa only [show (1 - (1:ℝ)/2)⁻¹ / 2 = 1 by norm_num] using
    (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2 < 1 by norm_num)).div_const 2

theorem mean (hx : 0 < x) (hy : 0 < y) :
    HasSum (level x y (fun t => t)) ((x+y)/2) :=
  level_sum (level_nonneg hx hy _ (fun _ ht => ht.1)) (level_first hx hy)
    (center_limit hx.le hy.le)

theorem moment (hx : 0 < x) (hy : 0 < y) :
    HasSum (level x y (fun t => t^2)) ((x+y)^2/3) :=
  level_sum (level_nonneg hx hy _ (fun t _ => sq_nonneg t)) (level_square hx hy)
    (square_limit hx.le hy.le)

end PureHeat.Grid
