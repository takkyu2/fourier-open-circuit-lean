module

public import Heat.Differences

/-! A discrete gradient estimate without differentiating the density error. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


variable {d : ℕ} {j l : Fin d} {M C : ℝ} {f g : Sites d → ℝ}


def osc (j : Fin d) (n : ℕ) (f : Sites d → ℝ) := ⨆ x, |diff j n f x|

theorem Bdd.osc_le (h : Bdd f M) (j : Fin d) (n : ℕ) : osc j n f ≤ 2*M :=
  ciSup_le (h.increment j n)

theorem Bdd.osc_spec (h : Bdd f M) (j : Fin d) (n : ℕ) : Bdd (diff j n f) (osc j n f) :=
  fun x => le_ciSup ⟨2*M,Set.forall_mem_range.mpr (h.increment j n)⟩ x

@[simp] theorem osc_zero (j : Fin d) (f : Sites d → ℝ) : osc j 0 f = 0 := by
  simp [osc,diff]

theorem semiconvex {w : ℕ → ℝ} (hz : w 0 = 0) (hc : 0 ≤ C)
    (hs : ∀ n : ℕ, w (n+1) ≤ (w n + w (n+2))/2 + 4*C) (N : ℕ) :
    (N:ℝ) * w 1 ≤ w N + 4*C*N^2 := by
  have e (n : ℕ) : w 1 ≤ w (n+1) - w n + 8*C*n := by
    induction n with
    | zero => simp [hz]
    | succ n ih => push_cast;linarith [hs n]
  induction N with
  | zero => simp [hz]
  | succ n ih => push_cast;nlinarith [e n]

theorem Defect.first (h : Defect j f C) (hc : 0 ≤ C) (hf : Bdd f M)
    (N : ℕ) (x : Sites d) : (N:ℝ) * |diff j 1 f x| ≤ 2*M + 4*C*N^2 := by
  have g (n : ℕ) : osc j (n+1) f ≤ (osc j n f + osc j (n+2) f)/2 + 4*C :=
    ciSup_le (h.smooth hc n _ _ (hf.osc_spec _ _) (hf.osc_spec _ _))
  exact (mul_le_mul_of_nonneg_left (hf.osc_spec j 1 x) (Nat.cast_nonneg N)).trans
    ((semiconvex (w:=fun n => osc j n f) (osc_zero j f) hc g N).trans (add_le_add_left (hf.osc_le j N) _))


theorem telescope (j : Fin d) (f : Sites d → ℝ) (n : ℕ) (x : Sites d) :
    diff j n f x = ∑ r ∈ range n, diff j 1 f (shift j r x) := by
  induction n with
  | zero => simp [diff]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    simp only [diff,shift_succ,shift_zero]
    ring

theorem accumulate (j : Fin d) (f : Sites d → ℝ) (h : Bdd (diff j 1 f) M) (n : ℕ) :
    Bdd (diff j n f) (n*M) := by
  intro x
  rw [telescope]
  refine (abs_sum_le_sum_abs _ _).trans <| le_trans (sum_le_sum fun r _ => h (shift j r x)) ?_
  simp

theorem exchange (j : Fin d) (f : Sites d → ℝ) (n : ℕ) (x : Sites d) :
    diff j 1 (diff j n f) x = diff j 1 f (shift j n x) - diff j 1 f x := by
  simp only [diff,show ∀ y, shift j 1 y = axes d j y from
    fun y => (shift_succ j 0 y).trans (by rw [shift_zero]),shift_after]
  ring

theorem Defect.scale {R : ℝ} (h : Defect j f C) (hc : 0 ≤ C) (_hm : 0 ≤ M)
    (hf : Bdd f (M*R^2)) (hr : 1 ≤ R) : Bdd (diff j 1 f) ((2*M+16*C)*R) := by
  intro x
  have r := Nat.le_ceil R
  have q := Nat.ceil_lt_add_one (by linarith : 0 ≤ R)
  have a := h.first hc hf ⌈R⌉₊ x
  have w : (⌈R⌉₊:ℝ)^2 ≤ (2*R)^2 := by gcongr;linarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < R)
  nlinarith [mul_le_mul_of_nonneg_right r (abs_nonneg (diff j 1 f x)),
    mul_le_mul_of_nonneg_left w hc]


theorem Defect.local_grad {R B δ : ℝ} {r : ℕ} (h : Defect j f C) (hc : 0 ≤ C)
    (hb : 0 ≤ B) (hf : Bdd (diff j 1 f) (B*R)) (hr : 0 < R)
    (hd : 1 ≤ δ * R) (hn : (r:ℝ) ≤ δ^2*R) (x : Sites d) :
    |diff j 1 f (shift j r x) - diff j 1 f x| ≤ (2*B+32*C)*δ*R := by
  rw [← exchange]
  have a : Bdd (diff j r f) (B * (δ*R)^2) := by
    intro x
    exact (accumulate j f hf r x).trans
      ((mul_le_mul_of_nonneg_right hn (mul_nonneg hb hr.le)).trans_eq (by ring))
  exact (h.increment j r).scale (by positivity) hb a hd x |>.trans_eq (by ring)

theorem Defect.secant {R B δ : ℝ} {r : ℕ} (h : Defect j f C) (hc : 0 ≤ C)
    (hb : 0 ≤ B) (hf : Bdd (diff j 1 f) (B*R)) (hr : 0 < R)
    (hd : 1 ≤ δ * R) (hn : (r:ℝ) ≤ δ^2*R) (hp : 0 < r) (x : Sites d) :
    |diff j r f x / (r*R) - diff j 1 f x / R| ≤ (2*B+32*C)*δ := by
  have e : |diff j r f x - r*diff j 1 f x| ≤ r*((2*B+32*C)*δ*R) := by
    rw [telescope j f r]
    have z : (r:ℝ)*diff j 1 f x = ∑ _ ∈ range r, diff j 1 f x := by simp
    rw [z,← sum_sub_distrib]
    have l (i : ℕ) (hi : i ∈ range r) :=
      h.local_grad hc hb hf hr hd (r:=i)
        ((Nat.cast_le.mpr (mem_range.mp hi).le).trans hn) x
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum l).trans_eq (by simp))
  rw [show diff j r f x / (r*R) - diff j 1 f x / R =
    (diff j r f x - r*diff j 1 f x)/(r*R) by field_simp,abs_div,
      abs_of_pos (by positivity : 0 < (r:ℝ)*R)]
  exact (div_le_iff₀ (by positivity)).mpr (e.trans_eq (by ring))

end PureHeat.Lattice
