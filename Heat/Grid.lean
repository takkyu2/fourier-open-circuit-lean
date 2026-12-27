module

public import Heat.Parity

/-! Untruncated dyadic meshes. Only one mesh (the selected one) is used
in the definition of a regular branch. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Grid

open Row

def scale (s : ℝ) : ℝ := (2 : ℝ) ^ Int.log 2 s
def mesh (r : ℕ) (s : ℝ) : ℝ := scale s / (4096 * (2 : ℝ)^r)
def cell (x h : ℝ) : ℕ := ⌊x / h⌋₊
def count (x y h : ℝ) : ℕ := cell x h + cell y h + 1
def point (x h : ℝ) (k : ℕ) : ℝ := x - delta (cell x h) k h

variable {x y s h : ℝ} {r k : ℕ}

theorem mesh_pos (r : ℕ) (s : ℝ) : 0 < mesh r s := by unfold mesh scale; positivity

theorem mesh_succ (r : ℕ) (s : ℝ) : 2 * mesh (r+1) s = mesh r s := by
  rw [mesh, mesh, pow_succ]; ring

theorem scale_bounds (hs : 0 < s) : scale s ≤ s ∧ s < 2 * scale s := by
  constructor
  · simpa [scale] using Int.zpow_log_le_self (b := 2) (by decide) hs
  · have ht := Int.lt_zpow_succ_log_self (b := 2) (by decide) s
    simpa [scale, zpow_add₀, mul_comm] using ht

theorem cell_spec (hx : 0 ≤ x) (hh : 0 < h) : (cell x h : ℝ) * h ≤ x ∧
    x < (cell x h : ℝ) * h + h := by
  constructor
  · exact (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  · simpa [one_mul, add_mul, cell] using
      (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))

theorem cell_double (x h : ℝ) : cell x (2 * h) = cell x h / 2 := by
  unfold cell
  simpa only [Nat.cast_ofNat, div_div, mul_comm h] using Nat.floor_div_natCast (x / h) 2

theorem count_bounds (hx : 0 < x) (hy : 0 < y) (r : ℕ) :
    4096 * 2^r ≤ count x y (mesh r (x+y)) ∧
    count x y (mesh r (x+y)) ≤ 2 * (4096 * 2^r) := by
  let h := mesh r (x+y)
  have hp : 0 < h := mesh_pos _ _
  have a := cell_spec hx.le hp
  have b := cell_spec hy.le hp
  have c : 4096 * (2 : ℝ)^r * h = scale (x+y) := by
    unfold h mesh
    field_simp
  obtain ⟨d,e⟩ := scale_bounds (add_pos hx hy)
  have h1 : 4096 * 2^r < cell x h + cell y h + 1 + 1 := by
    rw [← Nat.cast_lt (α := ℝ), ← mul_lt_mul_iff_left₀ hp]; push_cast
    linarith
  have h2 : cell x h + cell y h < 2 * (4096 * 2^r) := by
    rw [← Nat.cast_lt (α := ℝ), ← mul_lt_mul_iff_left₀ hp]; push_cast
    linarith
  exact ⟨Nat.le_of_lt_succ h1, h2⟩

theorem count_large (hx : 0 < x) (hy : 0 < y) (r : ℕ) :
    4096 ≤ count x y (mesh r (x+y)) := by
  exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (count_bounds hx hy r).1

theorem large_mass (hx : 0 < x) (hy : 0 < y) (r : ℕ) :
    2048 ≤ (count x y (mesh r (x+y)) : ℝ) * w r := by
  have h1 : 4096 * (2 : ℝ)^r ≤ count x y (mesh r (x+y)) := by
    exact_mod_cast (count_bounds hx hy r).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (positive_w r).le)
  rw [w, div_pow, one_pow]; field_simp; norm_num

theorem length_good (hx : 0 < x) (hy : 0 < y) (r : ℕ)
    (hk : k < count x y (mesh r (x+y))) :
    let h := mesh r (x+y)
    0 < Row.length r (count x y h) (cell x h) k ∧
      Row.length r (count x y h) (cell x h) k < 1/2 := by
  exact good_length (count_large hx hy r) (large_mass hx hy r)
    (by unfold count; omega) hk

def center (x y h : ℝ) : ℝ := x + ((cell y h : ℝ) - cell x h) * h / 2
def square (x y h : ℝ) : ℝ :=
  center x y h ^ 2 + (((count x y h : ℝ) * h)^2 - h^2) / 12

theorem coordD (x y h : ℝ) (k : ℕ) :
    point x h k = center x y h + h / 2 * D (count x y h) k := by
  unfold center D count point delta
  push_cast
  ring

theorem coordQ (x y h : ℝ) (k : ℕ) :
    point x h k ^ 2 = square x y h + center x y h * h * D (count x y h) k +
      h^2 / 12 * Q (count x y h) k := by
  rw [coordD x y, square, Q]
  ring

theorem center_double (x y h : ℝ) :
    center x y (2*h) = center x y h - h / 2 * offset (cell x h) (cell y h) := by
  unfold center offset
  rw [cell_double, cell_double]
  have twice (j : ℕ) : (j : ℝ) = 2 * ((j / 2 : ℕ) : ℝ) + (j % 2 : ℕ) :=
    by exact_mod_cast (show j = 2 * (j / 2) + j % 2 by omega)
  linear_combination h / 2 * twice (cell x h) - h / 2 * twice (cell y h)

theorem square_double (x y h : ℝ) :
    square x y (2*h) = square x y h - center x y h * h * offset (cell x h) (cell y h) +
      h^2 / 12 * defect (cell x h) (cell y h) := by
  rw [square, square, center_double]
  unfold defect count coarse
  rw [cell_double, cell_double]
  ring

theorem mesh_limit (s : ℝ) : Tendsto (fun r => mesh r s) atTop (𝓝 0) := by
  have a := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  exact tendsto_const_nhds.div_atTop
    (a.const_mul_atTop (by norm_num : (0:ℝ) < 4096))

theorem cell_limit (s : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun r => (cell x (mesh r s) : ℝ) * mesh r s) atTop (𝓝 x) := by
  have hd : Tendsto (fun r => x - mesh r s) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub (mesh_limit s)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hd tendsto_const_nhds ?_ ?_
  · intro r
    linarith [(cell_spec hx (mesh_pos r s)).2]
  · exact fun r => (cell_spec hx (mesh_pos r s)).1

theorem center_limit (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun r => center x y (mesh r (x+y))) atTop (𝓝 ((x+y)/2)) := by
  have a := (tendsto_const_nhds (x := x)).add
    (((cell_limit (x+y) hy).sub (cell_limit (x+y) hx)).div_const 2)
  rw [show (x + y) / 2 = x + (y - x)/2 by ring]
  simpa only [center, sub_mul] using a

theorem square_limit (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun r => square x y (mesh r (x+y))) atTop (𝓝 ((x+y)^2/3)) := by
  have b := (((cell_limit (x+y) hx).add (cell_limit (x+y) hy)).add (mesh_limit (x+y)))
  have a := ((center_limit hx hy).pow 2).add
    (((b.pow 2).sub ((mesh_limit (x+y)).pow 2)).div_const 12)
  rw [show (x+y)^2 / 3 = ((x+y)/2)^2 + ((x+y+0)^2 - 0^2)/12 by ring]
  simpa only [square, count, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using a

end PureHeat.Grid
