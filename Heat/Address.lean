module

public import Heat.Moments

/-! The countable partition of the incoming unit interval. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gate

open Row Grid

abbrev rationals : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange
theorem mem_rat {x : ℝ} : x ∈ rationals ↔ ∃ q : ℚ, (q : ℝ) = x := Iff.rfl

theorem ne_rat {x a : ℝ} (hx : Irrational x) (ha : a ∈ rationals) : x ≠ a := by
  obtain ⟨q, rfl⟩ := mem_rat.mp ha
  exact hx.ne_rat q

theorem ofNat_in (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : ℝ) ∈ rationals :=
  by simpa only [Nat.cast_ofNat] using natCast_mem rationals (ofNat(n) : ℕ)

theorem w_rat (r : ℕ) : w r ∈ rationals := by
  unfold w
  exact rationals.div_mem (rationals.pow_mem
    (rationals.div_mem rationals.one_mem (ofNat_in 2)) _) (ofNat_in 2)

theorem mesh_rat (r : ℕ) (s : ℝ) : mesh r s ∈ rationals := by
  unfold mesh scale
  exact rationals.div_mem (rationals.zpow_mem (ofNat_in 2) _)
    (rationals.mul_mem (ofNat_in 4096) (rationals.pow_mem (ofNat_in 2) _))

theorem length_rat (r N j k : ℕ) : Row.length r N j k ∈ rationals := by
  have b : bias N ∈ rationals := by
    unfold bias; split; exact rationals.zero_mem; exact rationals.one_mem
  have d (i : ℕ) : D N i ∈ rationals :=
    rationals.sub_mem (rationals.add_mem
      (rationals.mul_mem (ofNat_in 2) (natCast_mem rationals i)) rationals.one_mem)
        (natCast_mem rationals N)
  have a (i : ℕ) : alt i ∈ rationals := rationals.pow_mem (rationals.neg_mem rationals.one_mem) i
  unfold Row.length C size v z Q
  split <;> repeat' first
    | exact b
    | exact a _
    | exact d _
    | exact w_rat _
    | exact ofNat_in _
    | exact natCast_mem rationals _
    | exact rationals.one_mem
    | apply rationals.add_mem
    | apply rationals.div_mem
    | apply rationals.mul_mem
    | apply rationals.neg_mem

theorem base_rat (r : ℕ) : base r ∈ rationals :=
  rationals.sub_mem rationals.one_mem (rationals.mul_mem (ofNat_in 2) (w_rat _))

theorem start_rat (r N j k : ℕ) : start r N j k ∈ rationals :=
  rationals.add_mem (base_rat r) (rationals.sum_mem fun _ _ => length_rat _ _ _ _)

theorem base_zero : base 0 = 0 := by norm_num [base, w]
theorem base_succ (r : ℕ) : base (r+1) = base r + w r := by
  unfold base w; rw [pow_succ]; ring

theorem base_mono : StrictMono base :=
  strictMono_nat_of_lt_succ (fun r => by rw [base_succ]; exact lt_add_of_pos_right _ (positive_w r))

theorem base_lt (r : ℕ) : base r < 1 := by unfold base; linarith [positive_w r]

theorem base_limit : Tendsto base atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold base w
  simpa [show ∀ a : ℝ, 2 * (a/2) = a by intro a; ring] using
    (tendsto_const_nhds (x := (1:ℝ))).sub h

variable {r N j k : ℕ} {u : ℝ}

theorem start_zero (r N j : ℕ) : start r N j 0 = base r := by simp [start]
theorem start_succ (r N j k : ℕ) :
    start r N j (k+1) = start r N j k + Row.length r N j k := by
  simp only [start, sum_range_succ, add_assoc]
theorem start_end (r N j : ℕ) (hN : 0 < N) : start r N j N = base (r+1) := by
  rw [start, sumLength _ _ _ hN, base_succ]

def GoodRow (r N j : ℕ) : Prop := 4096 ≤ N ∧ 2048 ≤ N * w r ∧ j < N

theorem row_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : ℕ) :
    GoodRow r (count x y (mesh r (x+y))) (cell x (mesh r (x+y))) :=
  ⟨count_large hx hy r, large_mass hx hy r, by unfold count; omega⟩

theorem GoodRow.inc (h : GoodRow r N j) {k' : ℕ} (hk : k ≤ k') (h' : k' ≤ N) :
    start r N j k ≤ start r N j k' := by
  apply add_le_add_right
  refine sum_le_sum_of_subset_of_nonneg (range_mono hk) ?_
  intro i hi _
  exact (good_length h.1 h.2.1 h.2.2 ((mem_range.mp hi).trans_le h')).1.le

theorem GoodRow.bounds (h : GoodRow r N j) (hk : k < N) (hu : u ∈ segment r N j k) :
    base r < u ∧ u < base (r+1) := by
  rw [← start_zero r N j, ← start_end r N j (Nat.zero_le _ |>.trans_lt h.2.2)]
  exact ⟨lt_of_le_of_lt (h.inc (Nat.zero_le _) hk.le) hu.1,
    lt_of_lt_of_le hu.2 (h.inc hk le_rfl)⟩

theorem GoodRow.inside (h : GoodRow r N j) (hk : k < N) : segment r N j k ⊆ unit := by
  intro t ht
  obtain ⟨lo, hi⟩ := h.bounds hk ht
  exact ⟨base_zero ▸ lt_of_le_of_lt (base_mono.monotone (Nat.zero_le _)) lo,
    hi.trans (base_lt _)⟩

theorem GoodRow.unique (h : GoodRow r N j) {k' : ℕ} (hk : k < N) (hk' : k' < N)
    (hu : u ∈ segment r N j k) (hu' : u ∈ segment r N j k') : k = k' := by
  rcases lt_trichotomy k k' with a|a|a
  · exact False.elim ((lt_of_lt_of_le hu.2 (h.inc a hk'.le)).not_ge hu'.1.le)
  · exact a
  · exact False.elim ((lt_of_lt_of_le hu'.2 (h.inc a hk.le)).not_ge hu.1.le)

theorem cross (a : ℕ → ℝ) (h : ∀ i, a i ∈ rationals) (hi : Irrational u)
    (lo : a 0 < u) (ex : ∃ i, u < a i) :
    ∃ i, a i < u ∧ u < a (i+1) ∧ ∀ m, u < a m → i < m := by
  have hp : 0 < Nat.find ex := by
    have e := Nat.find_spec ex
    by_contra! e0
    rw [Nat.eq_zero_of_le_zero e0] at e
    exact lo.not_ge e.le
  refine ⟨Nat.find ex - 1, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (le_of_not_gt (Nat.find_min ex (by omega))) (ne_rat hi (h _)).symm
  · simpa only [Nat.sub_add_cancel hp] using Nat.find_spec ex
  · intro m hm
    have := Nat.find_min' ex hm
    omega

theorem level_exists (hu : u ∈ unit) (hi : Irrational u) :
    ∃ r, base r < u ∧ u < base (r+1) := by
  have e := (base_limit.eventually (lt_mem_nhds hu.2)).exists
  obtain ⟨r,a,b,_⟩ := cross base base_rat hi (by rw [base_zero]; exact hu.1) e
  exact ⟨r,a,b⟩

theorem level_unique {r' : ℕ} (a : base r < u ∧ u < base (r+1))
    (b : base r' < u ∧ u < base (r'+1)) : r = r' := by
  have := base_mono.lt_iff_lt.mp (a.1.trans b.2)
  have := base_mono.lt_iff_lt.mp (b.1.trans a.2)
  omega

theorem GoodRow.cover (h : GoodRow r N j) (hi : Irrational u)
    (hu : base r < u ∧ u < base (r+1)) : ∃ k, k < N ∧ u ∈ segment r N j k := by
  have lo : start r N j 0 < u := by rw [start_zero]; exact hu.1
  have up : u < start r N j N := by
    rw [start_end _ _ _ ((Nat.zero_le _).trans_lt h.2.2)]; exact hu.2
  obtain ⟨k,a,b,d⟩ := cross _ (start_rat r N j) hi lo ⟨N,up⟩
  exact ⟨k,d N up,a,b⟩

end PureHeat.Gate
