module

public import Heat.CutWave

/-! A complete pulse produces a difference of two adjacent phase factors. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

def sender (a : Sites d → ℝ) (h : Fin d → ℝ) (k : ℤ) (W : ℝ → ℝ) (i : Sites d) :=
  h (axis d k)/4 * (W (-crossAt d a i k) - W (-crossAt d a ((axes d (axis d k)).symm i) k))

def solve (a : Sites d → ℝ) (h : Fin d → ℝ) (k : ℤ) (W : ℝ → ℝ) (n : ℕ) :=
  fullCell (axes d) a h W 0 n k

theorem solve_rec (hd : dimensions d) (a : Sites d → ℝ) (h : Fin d → ℝ)
    (k : ℤ) (W : ℝ → ℝ) (n : ℕ) (i : Sites d) :
    solve a h k W (n+1) i =
      lazyStep (axes d) (axis d k) (solve a h (k+1) W n) i + sender a h k W i := by
  simp only [solve,cell_rec hd,zero_sub,sender]

theorem source_bound (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H) (hw : 0 ≤ ω)
    (k : ℤ) (θ : ℝ) : Bdd (sender a h k (wave ω θ)) (ω*H/4) := by
  intro i
  have p := ha.adj (i:=i) (x:=(axes d (axis d k)).symm i) (.inr ⟨axis d k,.inr rfl⟩)
  have z := wave_difference hw θ (-crossAt d a i k)
    (-crossAt d a ((axes d (axis d k)).symm i) k)
  have y : |-crossAt d a i k - -crossAt d a ((axes d (axis d k)).symm i) k| ≤ 1 := by
    rw [neg_sub_neg,crossAt,crossAt,add_sub_add_right_eq_sub]
    linarith
  rw [sender,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_mul (div_le_div_of_nonneg_right (hh _) (by norm_num))
    (z.trans (mul_le_of_le_one_right hw y)) (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans (hh (axis d k))) (by norm_num))).trans_eq (by ring)


theorem solve_inc (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 ≤ ω) (k : ℤ) (θ : ℝ) (n : ℕ) (i : Sites d) :
    |solve a h k (wave ω θ) (n+1) i - solve a h k (wave ω θ) n i| ≤ ω*H/4 := by
  induction n generalizing i k with
  | zero =>
    rw [solve_rec hd]
    have v (i : Sites d) (k) : solve a h k (wave ω θ) 0 i = 0 := rfl
    simp only [lazyStep,v,mul_zero,add_zero,zero_div,zero_add,sub_zero]
    exact source_bound ha hh hw k θ i
  | succ n ih =>
    rw [solve_rec hd,solve_rec hd a h k _ n,add_sub_add_right_eq_sub]
    exact chain_gap (ih (k+1)) 1 k i

theorem raw_bound (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 ≤ ω) (k : ℤ) (n : ℕ) (θ : ℝ) :
    Bdd (solve a h k (wave ω θ) n) (n*(ω*H/4)) := by
  intro i
  induction n with
  | zero =>
    change |(0:ℝ)| ≤ _
    simp
  | succ n ih =>
    have w := solve_inc hd ha hh hw k θ n i
    push_cast
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ih,abs_le.mp w]

end PureHeat.Frequency
