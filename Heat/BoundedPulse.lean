module

public import Heat.CellPair

/-! A volume-free bound on the integrated response of one cell. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {M H : ℝ} {x : Fin d → ℝ}

/-- A late round has only its immediate contribution. A completed round has
no immediate contribution. There is a gap between these two tests. -/
theorem future_zero (hd : dimensions d) (ha : short b a) {x i : X} (q : Adj b i x)
    (p : t ≤ crossAt d a i k + 1/8) (n : ℕ) :
    fullCell b a h G t n (k+1) x = 0 := by
  apply forecast_off hd ha (fun _ => G_left) h (0:Coeff X)
  rw [even_tick hd]
  have r := abs_le.mp (ha.adj q)
  unfold stamp crossAt eps at *
  rcases hd with rfl|rfl <;> norm_num at * <;> linarith

omit [NeZero d] in
theorem completed (ha : short b a) {x i : X} (q : Adj b i x)
    (p : crossAt d a i k + 1/8 ≤ t) :
    G (t - crossAt d a x k) = 1 := by
  apply G_right
  have r := abs_le.mp (ha.adj q)
  unfold crossAt eps at *
  linarith

theorem instant (hd : dimensions d) (ha : short b a) {i : X}
    (p : t ≤ crossAt d a i k + 1/8) (n : ℕ) :
    fullCell b a h G t (n+1) k i =
      (h (axis d k)/4) * (G (t - crossAt d a i k) -
        G (t - crossAt d a ((b (axis d k)).symm i) k)) := by
  rw [cell_rec hd,lazyStep,future_zero hd ha (.inl rfl) p,
    future_zero hd ha (.inr ⟨_,.inl rfl⟩) p,future_zero hd ha (.inr ⟨_,.inr rfl⟩) p]
  ring

theorem complete_rec (hd : dimensions d) (ha : short b a) {i : X}
    (p : crossAt d a i k + 1/8 ≤ t) (n : ℕ) :
    fullCell b a h G t (n+1) k i =
      lazyStep b (axis d k) (fullCell b a h G t n (k+1)) i := by
  rw [cell_rec hd,completed ha (.inl rfl) p,completed ha (.inr ⟨_,.inr rfl⟩) p]
  ring

theorem full_bound (hd : dimensions d) (ha : short b a) (hh : ∀ j, |h j| ≤ H)
    (t : ℝ) (n : ℕ) (k : ℤ) (i : X) : |fullCell b a h G t n k i| ≤ H/4 := by
  have hH := (abs_nonneg _).trans (hh (axis d k))
  induction n generalizing k i with
  | zero =>
    change |(0:ℝ)| ≤ H/4
    rw [abs_zero]
    positivity
  | succ n ih =>
    rcases le_total t (crossAt d a i k + 1/8) with p|p
    · rw [instant hd ha p,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      apply (mul_le_mul (div_le_div_of_nonneg_right (hh _) (by norm_num)) _ (abs_nonneg _)
        (by positivity : 0 ≤ H/4)).trans (mul_one _).le
      rw [abs_le]
      have u := G_range (t - crossAt d a i k)
      have v := G_range (t - crossAt d a ((b (axis d k)).symm i) k)
      constructor <;> linarith [u.1,u.2,v.1,v.2]
    · rw [complete_rec hd ha p,lazyStep,abs_le]
      constructor <;> linarith [abs_le.mp (ih (k+1) i),
        abs_le.mp (ih (k+1) (b (axis d k) i)),abs_le.mp (ih (k+1) ((b (axis d k)).symm i))]

end PureHeat.Reply
