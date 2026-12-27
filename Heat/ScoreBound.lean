module

public import Heat.BranchScore

/-! Uniform cost at any fixed depth, independent of pair energy. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Grid Classical
variable {p : Pair} {z : State} {c : Code} {r k : ℕ} {ψ : Code → ℝ} {v : ℝ}

def maxCount (r : ℕ) : ℝ := (2:ℝ) * (4096 * 2^r)

theorem patch_count (q : patch c p) : (c.N:ℝ) ≤ maxCount c.r := by
  have k := (count_bounds q.cells.1 q.cells.2.1 c.r).2
  rw [q.mesh_eq,q.cells.2.2.2] at k
  unfold maxCount
  exact_mod_cast k

theorem patch_min (q : patch c p) :
    1 ≤ c.len * (8 * maxCount c.r / (7 * Row.w c.r)) := by
  have m := q.row
  have h := (Row.length_bounds m.1 m.2.1 m.2.2 q.2.1).1
  have s : 0 < (c.N:ℝ) := by exact_mod_cast (show 0 < c.N by linarith [m.1])
  have k : 0 < 7 * Row.w c.r := mul_pos (by norm_num) (Row.positive_w _)
  rw [← mul_div_assoc,le_div_iff₀ k,one_mul]
  exact ((div_le_iff₀ (by positivity : 0 < 8 * (c.N:ℝ))).mp h).trans
    (mul_le_mul_of_nonneg_left (by gcongr; exact patch_count q) q.width.1.le)

def cost (r : ℕ) := 8 * maxCount r / (7 * Row.w r)

theorem score_bound {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ c p, patch c p → c.r = r → |ψ c| ≤ B) (z : State) :
    |score r ψ z| ≤ B * cost r := by
  have nn : 0 ≤ B * cost r := by
    have := Row.positive_w r
    unfold cost maxCount;positivity
  unfold score
  split
  next hx =>
    let a := hx.choose
    have q : patch a z.1 := hx.choose_spec.1
    unfold factor
    split
    next j =>
      rw [abs_div,abs_of_pos q.width.1,div_le_iff₀ q.width.1]
      apply (h a z.1 q j).trans
      rw [mul_assoc,mul_comm (cost r),← j]
      exact le_mul_of_one_le_right hb (patch_min q)
    next => rwa [abs_zero]
  next => rwa [abs_zero]

end PureHeat.Charges
