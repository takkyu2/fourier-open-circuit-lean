module

public import Heat.Ordinary

/-! Products of complete rounds and their period of two layers. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

theorem period_axis (hd : dimensions d) (k : ℤ) :
    axis d (k+2) = axis d k := by
  have p := label_axis (d:=d) (k+2)
  have q := label_axis (d:=d) k
  unfold label at *
  rcases hd with rfl|rfl <;> norm_cast at p q <;> omega

theorem period_chain (hd : dimensions d) (f : Sites d → ℝ) (n : ℕ) (k : ℤ) :
    chain f n (k+2) = chain f n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain,period_axis hd,show k+2+1=k+1+2 by ring,ih]

theorem in_series (f : Sites d → ℝ) (n m : ℕ) (k : ℤ) :
    chain f (n+m) k = chain (chain f m (k+n)) n k := by
  induction n generalizing k with
  | zero => simp [chain]
  | succ n ih =>
    rw [Nat.succ_add,chain,chain,ih]
    rw [show k+1+n=k+((n+1:ℕ):ℤ) by omega]

theorem left_two (hd : dimensions d) (f : Sites d → ℝ) (n : ℕ) (k : ℤ) :
    chain (chain f n k) 2 k = chain f (n+2) k := by
  rw [Nat.add_comm n,in_series]
  norm_num [period_chain hd]

theorem right_two (hd : dimensions d) (f : Sites d → ℝ) (n : ℕ) (k : ℤ) :
    chain (chain f 2 k) (2*n) k = chain f (2*n+2) k := by
  rw [in_series f (2*n) 2 k]
  have w : chain f 2 (k+((2*n:ℕ):ℤ)) = chain f 2 k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show k+((2*(n+1):ℕ):ℤ) = k+((2*n:ℕ):ℤ)+2 by omega,period_chain hd,ih]
  rw [w]

theorem chain_diff (j : Fin d) (f : Sites d → ℝ) (n : ℕ) (k : ℤ) :
    Lattice.diff j 1 (chain f n k) = chain (Lattice.diff j 1 f) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [chain,diff_step,ih,chain]


theorem chain_axpy (f l : Sites d → ℝ) (n : ℕ) (k : ℤ) (r s : ℝ) :
    chain (fun i => r * f i + s * l i) n k =
      fun i => r * chain f n k i + s * chain l n k i := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    ext i
    rw [chain,chain,chain,ih]
    unfold lazyStep; ring

theorem chain_gap (hf : ∀ i, |f i - l i| ≤ M) (n : ℕ) (k : ℤ) (i : Sites d) :
    |chain f n k i - chain l n k i| ≤ M := by
  have h₀ : Bdd (fun i => 1 * f i + (-1:ℝ) * l i) M :=
    fun i => by simpa [sub_eq_add_neg] using hf i
  have y := chain_bound h₀ n k i
  rw [chain_axpy] at y
  simpa [sub_eq_add_neg] using y

theorem twice (hd : dimensions d) (hf : Bdd f A) (hA : 0 ≤ A) (hR : 0 < R)
    (k : ℤ) (j : Fin d) :
    Bdd (Lattice.diff j 1 (Lattice.diff j 1 (chain f (2*R^2+2*R^2) k)))
      (16*A/(R:ℝ)^2) := by
  rw [in_series,chain_diff j (chain _ _ _)]
  have w : Bdd (Lattice.diff j 1 (chain f (2*R^2) (k+((2*R^2:ℕ):ℤ)))) (4*A/R) := by
    intro i
    rw [Lattice.diff,shift_succ,shift_zero]
    exact chain_grad hd hf hA hR _ _ _
  intro i
  rw [Lattice.diff,shift_succ,shift_zero]
  exact (chain_grad hd w (by positivity) hR k j i).trans_eq (by ring)

end PureHeat.Frequency
