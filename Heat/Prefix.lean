module

public import Heat.WaveSystem

/-! Compare a time cutoff to full oscillatory pulses up to its last round. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

theorem prefix_small (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (p : M ≤ crossAt d a i k + 1/8) (n : ℕ) :
    |solve a h k (front ω θ M) (n+1) i| ≤ H := by
  have v := hh (axis d k)
  have u := (abs_nonneg _).trans v
  rw [solve_rec hd,lazyStep,next_zero hd ha (.inl rfl) p,
    next_zero hd ha (.inr ⟨_,.inl rfl⟩) p,next_zero hd ha (.inr ⟨_,.inr rfl⟩) p]
  simp only [mul_zero,zero_add,zero_div,sender,abs_mul,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_mul (div_le_div_of_nonneg_right v (by norm_num))
    ((abs_sub ..).trans (add_le_add (front_bound ..) (front_bound ..)))
    (abs_nonneg _) (by positivity)).trans (by linarith)

theorem source_eq (ha : short (axes d) a) (p : crossAt d a i k + 1/8 ≤ M)
    (h : Fin d → ℝ) (ω θ : ℝ) :
    sender a h k (front ω θ M) i = sender a h k (wave ω θ) i := by
  have l (x) (v : Adj (axes d) i x) : eps ≤ M + -crossAt d a x k := by
    have z := abs_le.mp (ha.adj v)
    unfold crossAt eps at *
    linarith
  rw [sender,front_late (l _ (.inl rfl)),front_late (l _ (.inr ⟨_,.inr rfl⟩)),sender]

theorem prefix_compare (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (M θ : ℝ) (n : ℕ) (k : ℤ) (i : Sites d) :
    |solve a h k (front ω θ M) n i - solve a h k (wave ω θ) n i| ≤ 701*H := by
  have hH := (abs_nonneg _).trans (hh (axis d k))
  induction n generalizing i k with
  | zero =>
    change |(0:ℝ)-0| ≤ _
    rw [sub_zero,abs_zero]
    positivity
  | succ n ih =>
    rcases le_total M (crossAt d a i k+1/8) with p|p
    · exact (abs_sub ..).trans ((add_le_add (prefix_small hd ha hh p n)
        (solve_bound hd ha hh hw hu k (n+1) θ i)).trans_eq (by ring))
    rw [solve_rec hd,solve_rec hd,source_eq ha p,add_sub_add_right_eq_sub]
    exact chain_gap (ih (k+1)) 1 k i

theorem prefix_bound (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (M θ : ℝ) (n : ℕ) (k : ℤ) :
    Bdd (solve a h k (front ω θ M) n) (1401*H) := by
  intro i
  have l := prefix_compare hd ha hh hw hu M θ n k i
  have r := solve_bound hd ha hh hw hu k n θ i
  rw [abs_le]
  constructor <;> linarith [abs_le.mp l,abs_le.mp r]

end PureHeat.Frequency
