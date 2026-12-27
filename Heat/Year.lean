module

public import Heat.LongLag

/-! Exact period shift of backward tests and a gap before the first descendant. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

omit [NeZero d] in
theorem index_add (e : Links X d) (m l : ℤ) : index e (m+l) = index e m + 2*d*l := by
  unfold index label; ring

theorem visit_add (b : Moves X d) (k m : ℤ) (i : Port X) :
    visit b (k+2*d*m) i = visit b k i ∧ year d (k+2*d*m) = year d k + m := by
  have y := at_node b (visit b k i) (year d k+m) i.1
  have z := year_index (visit b k i) (year d k+m)
  rw [index_add,idx,own] at y
  rw [index_add,idx] at z
  exact ⟨y,z⟩

theorem tick_add (b : Moves X d) (a : X → ℝ) (k m : ℤ) (i : Port X) :
    tick b a (k+2*d*m) i = tick b a k i + m := by
  rw [tick,tick,(visit_add b k m i).1,(visit_add b k m i).2]
  unfold Lattice.center
  push_cast;ring

theorem forecast_add (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (c : Coeff X)
    (W : ℝ → ℝ) (t : ℝ) (n : ℕ) (k m : ℤ) :
    forecast b a h c W (t+m) n (k+2*d*m) = forecast b a h c W t n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    ext i
    rw [advance,advance h c W t n b a k, tick_add, (visit_add b k m i).1,
      show k+2*(d:ℤ)*m+1 = k+1+2*d*m by ring,ih]
    simp only [add_sub_add_right_eq_sub]

theorem jump_period (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ)
    (W : ℝ → ℝ) (t : ℝ) (n : ℕ) (e : Links X d) (m : ℤ) :
    jump b a h W e m (t+m) n = jump b a h W e 0 t n := by
  have eq : index e m + 1 = index e 0 + 1 + 2*d*m := by
    have y := index_add e 0 m
    rw [zero_add] at y
    linarith
  simp only [jump,eq,forecast_add]

theorem jump_early (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ) (hw : VanishLeft W)
    (p : t+eps ≤ center a e m + step) (n : ℕ) : jump b a h W e m t n = 0 := by
  have f (r) : forecast b a h 0 W t n (index e m+1) (node (wiring b) e r) = 0 := by
    have l := tick_strict hd ha (node (wiring b) e r) (by omega : index e m < index e m+1)
    rw [tick_node] at l
    exact forecast_off hd ha hw h 0 (p.trans l.le) n
  have f₀ := f false
  have f₁ := f true
  simp only [node,Bool.false_eq_true,↓reduceIte] at f₀ f₁
  simp [jump,f₀,f₁]

end PureHeat.Reply
