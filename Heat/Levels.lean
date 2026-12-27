module

public import Heat.Cells

/-! Exact half-open enumeration of all integer crossings of a transverse affine coordinate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Cut

open Classical
variable {v a R L s : ℝ} {k : ℤ} {n : ℕ}

/- `Cut.hand` is defined in Heat.Specification.
The origin on a transverse grid need not belong to the segment. -/

@[simp] theorem hand_abs (v : ℝ) : |(hand v:ℝ)| = 1 := by unfold hand;split <;> simp

@[simp] theorem hand_sq (v : ℝ) : hand v * hand v = 1 := by unfold hand;split <;> simp

theorem hand_mul (v : ℝ) : (hand v:ℝ)*v = |v| := by
  unfold hand;split
  · rename_i h; simp [abs_of_pos h]
  · rename_i h; simp [abs_of_nonpos (le_of_not_gt h)]

theorem hand_speed (v : ℝ) : (hand v:ℝ)*|v| = v := by
  rw [← hand_mul,← mul_assoc,← Int.cast_mul,hand_sq,Int.cast_one,one_mul]

theorem offset_range (R a v : ℝ) : offset R a v ∈ Set.Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.le_ceil _),by unfold offset; linarith [Int.ceil_lt_add_one ((hand v:ℝ)*(R*a))]⟩

theorem hit_mem (hr : 0 < R) (hv : v ≠ 0) :
    n ∈ range (count R a v L) ↔ hitTime R a v n ∈ Set.Ico 0 L := by
  have r : 0 < R*|v| := by positivity
  have z := (offset_range R a v).1
  rw [mem_range,count,Nat.lt_ceil,hitTime,Set.mem_Ico,div_lt_iff₀ r]
  constructor
  · exact fun h => ⟨by positivity,by linarith⟩
  · intro h;linarith [h.2]

theorem level_eq (hr : 0 < R) (hv : v ≠ 0) (a : ℝ) (n : ℕ) :
    R*(a+hitTime R a v n*v) = level R a v n := by
  have q : (hand v : ℝ) ≠ 0 := abs_pos.mp (by rw [hand_abs];norm_num)
  apply mul_left_cancel₀ q
  rw [level,Int.cast_mul,← mul_assoc (hand v:ℝ) (hand v:ℝ),← Int.cast_mul,hand_sq,
    Int.cast_one,one_mul,Int.cast_add,Int.cast_natCast]
  rw [show (hand v:ℝ)*(R*(a+hitTime R a v n*v)) =
    (hand v:ℝ)*(R*a) + hitTime R a v n*(R*((hand v:ℝ)*v)) by ring,
    hand_mul,hitTime,div_mul_cancel₀ _ (by positivity)]
  unfold offset;ring

theorem level_inj (R a v : ℝ) : Function.Injective (level R a v) := by
  intro i j h
  have y := congrArg (fun k => hand v*k) h
  simp only [level,← mul_assoc,hand_sq,one_mul,add_right_inj,Int.ofNat_inj] at y
  exact y

theorem all_levels (hr : 0 < R) (hv : v ≠ 0) (hs : s ∈ Set.Ico 0 L)
    (h : R*(a+s*v) = k) : ∃ n ∈ range (count R a v L), hitTime R a v n = s := by
  have e : (↑(hand v*k):ℝ) = (hand v:ℝ)*(R*a) + s*(R*|v|) := by
    rw [Int.cast_mul,← h,← hand_mul];ring
  have p : ⌈(hand v:ℝ)*(R*a)⌉ ≤ hand v*k :=
    Int.ceil_le.mpr (by rw [e];exact le_add_of_nonneg_right (mul_nonneg hs.1 (by positivity)))
  obtain ⟨n,hk⟩ := Int.le.dest p
  have b : hitTime R a v n = s := by
    rw [← hk,Int.cast_add,Int.cast_natCast] at e
    rw [hitTime,div_eq_iff (by positivity)]
    unfold offset;linarith
  exact ⟨n,(hit_mem hr hv).mpr (b.symm ▸ hs),b⟩

theorem count_floor (hr : 0 < R) (hv : v ≠ 0) (hl : 0 ≤ L) :
    Lattice.blocks (R*|v|) L ≤ count R a v L ∧ count R a v L ≤ Lattice.blocks (R*|v|) L + 1 := by
  have o := offset_range R a v
  have p := Nat.floor_le (show 0 ≤ R*|v| * L by positivity)
  have q := Nat.le_ceil (R*|v| * L-offset R a v)
  unfold count Lattice.blocks
  have t := Nat.lt_floor_add_one (R*|v| * L)
  constructor
  · by_contra! h
    have e : (⌈R*|v| * L-offset R a v⌉₊:ℝ)+1 ≤ ⌊R*|v| * L⌋₊ := by
      exact_mod_cast Nat.succ_le_of_lt h
    linarith [o.2]
  · rw [Nat.ceil_le,Nat.cast_add,Nat.cast_one];linarith [o.1]

end PureHeat.Cut
