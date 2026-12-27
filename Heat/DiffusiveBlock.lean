module

public import Heat.Parabolic

/-! Smoothing of the product of complete rounds, uniform in dimension one and two. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {M H : ℝ} {x : Fin d → ℝ}

variable {f : Sites d → ℝ} {R p : ℕ}

def chain (f : Sites d → ℝ) : ℕ → ℤ → Sites d → ℝ
  | 0, _ => f
  | n+1, k => lazyStep (axes d) (axis d k) (chain f n (k+1))

theorem chain_bound (hf : Bdd f M) (n : ℕ) (k : ℤ) : Bdd (chain f n k) M := by
  induction n generalizing k with
  | zero => exact hf
  | succ n ih => exact lazy_bound (ih _) _

theorem axis_pair (hd : dimensions d) (k : ℤ) (j : Fin d) :
    j = axis d k ∨ j = axis d (k+1) := by
  have g := label_axis (d:=d) k
  have v := label_axis (d:=d) (k+1)
  unfold label at *
  rcases hd with rfl|rfl <;> norm_cast at g v <;> omega

theorem chain_good (hd : dimensions d) (hf : Bdd f M) (hM : 0 ≤ M) (hR : 0 < R)
    (hp : p ≤ R^2) (k : ℤ) (j : Fin d) :
    Good M R p j (chain f (2*p) k) := by
  induction p generalizing k with
  | zero => exact good_start hM hR hf j
  | succ p ih =>
    rw [show 2*(p+1) = 2*p+1+1 by omega,chain,chain]
    have q := ih (by omega) (k+1+1)
    have z := chain_bound hf (2*p) (k+1+1)
    rcases axis_pair hd k j with rfl|rfl
    · exact Good.improve hM hR hp (lazy_bound z _) (q.propagate _)
    · exact (Good.improve hM hR hp z q).propagate _

theorem chain_grad (hd : dimensions d) (hf : Bdd f M) (hM : 0 ≤ M) (hR : 0 < R)
    (k : ℤ) (j : Fin d) (i : Sites d) :
    |chain f (2*R^2) k (axes d j i) - chain f (2*R^2) k i| ≤ 4*M/R := by
  have z := chain_good hd hf hM hR (le_refl _) k j 1 hR i
  rw [Lattice.diff,shift_succ,shift_zero] at z
  refine z.trans ?_
  unfold barrier
  push_cast
  field_simp
  linarith

end PureHeat.Reply
