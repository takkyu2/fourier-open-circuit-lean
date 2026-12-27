module

public import Heat.BoundedPulse
public import Heat.DiffusiveBlock

/-! A derivative bound after many complete rounds in the cone of the source. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {M H : ℝ} {x : Fin d → ℝ}

variable {α : Sites d → ℝ} {p R : ℕ}

theorem full_chain (hd : dimensions d) (ha : short (axes d) α)
    {i : Sites d} (q : stamp d α i k + 2*p ≤ t) (n : ℕ) :
    fullCell (axes d) α h G t (p+n) k i =
      chain (fullCell (axes d) α h G t n (k+(p:ℤ))) p k i := by
  induction p generalizing k i with
  | zero => simp [chain]
  | succ p ih =>
    have a : crossAt d α i k + 1/8 ≤ t := by
      have g : (0:ℝ) ≤ p := by positivity
      unfold crossAt stamp at *
      rcases hd with rfl|rfl <;> norm_num at q ⊢ <;> linarith
    have y (x) (v : Adj (axes d) i x) : stamp d α x (k+1) + 2*p ≤ t := by
      have z := abs_le.mp (ha.adj v)
      unfold stamp at *
      rcases hd with rfl|rfl <;> norm_num at q ⊢ <;> linarith
    rw [Nat.succ_add,complete_rec hd ha a,chain,show k+((p+1:ℕ):ℤ) = k+1+p by omega]
    unfold lazyStep
    rw [ih (y _ (.inl rfl)),ih (y _ (.inr ⟨_,.inl rfl⟩)),ih (y _ (.inr ⟨_,.inr rfl⟩))]

theorem jump_bound (hd : dimensions d) (ha : short (axes d) α) (hh : ∀ j, |h j| ≤ H)
    (hR : 0 < R) (hr : 4*(R:ℝ)^2+2 ≤ M) {y : ℝ} (hy : -(1/2:ℝ) ≤ y)
    (i : Sites d) (j : Fin d) (n : ℕ) :
    |jump (axes d) α h G (i,j,true) 0 (phase d α (i,j,true)+(M+y))
      (2*(2*R^2+n))| ≤ H/(2*R) := by
  let k := label j 0 + 1
  let t := phase d α (i,j,true)+(M+y)
  have z (x) (p : Adj (axes d) i x) : stamp d α x k + 2*((2*R^2:ℕ):ℝ) ≤ t := by
    have g := abs_le.mp (ha.adj p)
    have v := z_time hd α i j 0
    rw [Lattice.center,Int.cast_zero,add_zero] at v
    unfold t
    rw [v]
    unfold stamp crossAt k
    rcases hd with rfl|rfl <;> norm_num <;> linarith
  have v : index (i,j,true) 0 + 1 = 2*k := by simp [index,k];ring
  have u : 0 ≤ H := (abs_nonneg _).trans (hh j)
  simp only [jump,v,A,B,wiring,↓reduceIte,cell_pair]
  rw [full_chain hd ha (z _ (.inr ⟨_,.inl rfl⟩)),full_chain hd ha (z _ (.inl rfl)),
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right (chain_grad hd
    (full_bound hd ha hh t n _) (by positivity) hR k j i) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end PureHeat.Reply
