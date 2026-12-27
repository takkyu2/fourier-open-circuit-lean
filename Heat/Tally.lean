module

public import Heat.Gradient

/-! Time sums taken separately for each axis, with uniformly bounded endpoint errors. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock
variable {d : ℕ} {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)} {x y : Sites d}
  {M t u : ℝ} {j l : Fin d} {N : ℕ}


def start (a : Sites d → ℝ) (t : ℝ) (x : Sites d) := ⌊t - a x⌋ + 5

def tally (f : ℤ → ℝ) (m : ℤ) (N : ℕ) := ∑ s ∈ range N, f (m+s)

def term (a : Sites d → ℝ) (q : ℝ → Coeff (Sites d)) (j : Fin d) (x : Sites d) (m : ℤ) :=
  localT d a q (label j m) x

def potential (a : Sites d → ℝ) (t : ℝ) (q : ℝ → Coeff (Sites d)) (N : ℕ)
    (j : Fin d) (x : Sites d) := tally (term a q j x) (start a t x) N

def Bounded (q : ℝ → Coeff (Sites d)) (t M : ℝ) : Prop := ∀ u, t ≤ u → ∀ i, |q u i| ≤ M

theorem start_time (a : Sites d → ℝ) (t : ℝ) (x : Sites d) :
    t+4 ≤ a x + start a t x ∧ a x + start a t x ≤ t+5 := by
  unfold start;push_cast
  constructor <;> linarith [Int.floor_le (t-a x),Int.lt_floor_add_one (t-a x)]

theorem neighbor_start (ha : short (axes d) a) (h : Adj (axes d) x y) (t : ℝ) :
    start a t y - 1 ≤ start a t x ∧ start a t x ≤ start a t y + 1 := by
  have e := abs_le.mp (ha.adj h)
  have k : (start a t y:ℝ) - 2 < start a t x ∧ (start a t x:ℝ) < start a t y + 2 := by
    constructor <;> linarith [start_time a t x,start_time a t y]
  norm_cast at k
  omega

theorem label_time (hd : dimensions d) (a : Sites d → ℝ) (x : Sites d) (j : Fin d) (m : ℤ) :
    a x + m ≤ stamp d a x (label j m) ∧ stamp d a x (label j m) ≤ a x + m + 1 := by
  have h : (j.val:ℝ) < d := by exact_mod_cast j.isLt
  have z : 0 ≤ (j.val:ℝ) := by positivity
  rcases hd with rfl|rfl <;> norm_num [label,stamp]
  norm_num only [Nat.cast_ofNat] at h
  constructor <;> linarith

theorem term_le (hd : dimensions d) (hb : Bounded q t M) (j : Fin d)
    {m : ℤ} (h : start a t x - 1 ≤ m) : |term a q j x m| ≤ M := by
  apply hb
  have e : (start a t x:ℝ) - 1 ≤ m := by exact_mod_cast h
  linarith [start_time a t x,label_time hd a x j m]

theorem tally_shift (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    tally f (m+1) N - tally f m N = f (m+N) - f m := by
  induction N with
  | zero => simp [tally]
  | succ n ih =>
    unfold tally at *
    rw [sum_range_succ,sum_range_succ]
    push_cast
    rw [show m+1+(n:ℤ) = m+(n+1) by ring]
    linarith

theorem offset_le (hd : dimensions d) (hb : Bounded q t M)
    (j : Fin d) (N : ℕ) {m : ℤ} (h : start a t x - 1 ≤ m ∧ m ≤ start a t x + 1) :
    |tally (term a q j x) m N - potential a t q N j x| ≤ 2*M := by
  have f (l : ℤ) (hl : start a t x - 1 ≤ l) :
      |tally (term a q j x) (l+1) N - tally (term a q j x) l N| ≤ 2*M := by
    rw [tally_shift,two_mul]
    exact (abs_sub _ _).trans (add_le_add (term_le hd hb j (by omega)) (term_le hd hb j hl))
  unfold potential
  rcases lt_trichotomy m (start a t x) with e|e|e
  · rw [abs_sub_comm]
    simpa only [show m+1 = start a t x by omega] using f m h.1
  · rw [e,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (hb t le_rfl (false,x)))
  · rw [show m = start a t x + 1 by omega]
    exact f _ (by omega)

theorem potential_le (hd : dimensions d) (hb : Bounded q t M) (a : Sites d → ℝ)
    (j : Fin d) (N : ℕ) : Bdd (potential a t q N j) (N*M) := by
  intro x
  unfold potential tally
  apply (abs_sum_le_sum_abs _ _).trans
  have f (s : ℕ) (_ : s ∈ range N) := term_le hd hb j (a:=a) (x:=x)
    (m:=start a t x + s) (by omega)
  exact (sum_le_sum f).trans_eq (by simp)

end PureHeat.Lattice
