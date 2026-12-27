module

public import Heat.Differences

/-! Finite-value comparison for a parabolic barrier in separation distance. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice
variable {d R m p c : ℕ} {M : ℝ} {f : Sites d → ℝ} {j : Fin d}

def barrier (M : ℝ) (R c m : ℕ) :=
  2*M * ((R:ℝ)^2 - c + m*(2*R - (m:ℝ))) / (R:ℝ)^2

def Good (M : ℝ) (R c : ℕ) (j : Fin d) (f : Sites d → ℝ) : Prop :=
  ∀ m ≤ R, Bdd (Lattice.diff j m f) (barrier M R c m)

theorem bar_edge (hM : 0 ≤ M) (hR : 0 < R) (hc : c ≤ R^2)
    (hm : m ≤ R) (p : c = 0 ∨ m = R) :
    2*M ≤ barrier M R c m := by
  rw [barrier,le_div_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have l : (m:ℝ) ≤ R := by exact_mod_cast hm
  have k : (c:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hc
  rcases p with rfl|rfl
  · push_cast
    linarith [mul_nonneg (by positivity : (0:ℝ) ≤ m) (by linarith : (0:ℝ) ≤ 2*R-(m:ℝ))]
  · linarith

theorem good_start (hM : 0 ≤ M) (hR : 0 < R) (hf : Bdd f M) (j : Fin d) :
    Good M R 0 j f :=
  fun m hm x => (hf.increment j m x).trans (bar_edge hM hR (Nat.zero_le _) hm (.inl rfl))

theorem Good.propagate (hf : Good M R c j f) (l : Fin d) :
    Good M R c j (lazyStep (axes d) l f) := by
  intro m hm
  rw [diff_step]
  exact lazy_bound (hf m hm) l

theorem Good.improve (hM : 0 ≤ M) (hR : 0 < R) (hc : c+1 ≤ R^2)
    (hf : Bdd f M) (q : Good M R c j f) :
    Good M R (c+1) j (lazyStep (axes d) j f) := by
  intro m hm x
  by_cases y : m = R
  · exact ((lazy_bound hf j).increment j m x).trans (bar_edge hM hR hc hm (.inr y))
  cases m with
  | zero =>
    have k : ((c+1:ℕ):ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hc
    simpa [Lattice.diff,barrier] using
      div_nonneg (mul_nonneg (by positivity : 0 ≤ 2*M) (sub_nonneg.mpr k)) (sq_nonneg (R:ℝ))
  | succ n =>
    refine (half_bound n _ _ (q n (by omega)) (q (n+2) (by omega)) x).trans_eq ?_
    unfold barrier
    push_cast
    ring

end PureHeat.Reply
