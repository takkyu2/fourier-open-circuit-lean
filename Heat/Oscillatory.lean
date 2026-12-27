module

public import Heat.Prefix

/-! The difference of two late cutoffs evolves by pure averaging near the source. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

def difference (a : Sites d → ℝ) (h : Fin d → ℝ) (ω θ M L : ℝ) (n : ℕ) (k : ℤ) :=
  fun i => solve a h k (front ω θ L) n i - solve a h k (front ω θ M) n i

theorem delta_bound (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (θ M L : ℝ) (n : ℕ) (k : ℤ) :
    Bdd (difference a h ω θ M L n k) (2802*H) :=
  fun i => (abs_sub ..).trans ((add_le_add
    (prefix_bound hd ha hh hw hu L θ n k i) (prefix_bound hd ha hh hw hu M θ n k i)).trans_eq
      (by ring))

theorem delta_rec (hd : dimensions d) (ha : short (axes d) a)
    (p : crossAt d a i k + 1/8 ≤ M) (q : crossAt d a i k + 1/8 ≤ L) (n : ℕ) :
    difference a h ω θ M L (n+1) k i =
      lazyStep (axes d) (axis d k) (difference a h ω θ M L n (k+1)) i := by
  simp only [difference,solve_rec hd,source_eq ha p,source_eq ha q,lazyStep]
  ring
theorem delta_chain (hd : dimensions d) (ha : short (axes d) a)
    {p : ℕ} (hM : t ≤ M) (hL : t ≤ L) (q : stamp d a i k + 2*p ≤ t) (n : ℕ) :
    difference a h ω θ M L (p+n) k i =
      chain (difference a h ω θ M L n (k+(p:ℤ))) p k i := by
  induction p generalizing k i with
  | zero => simp [chain]
  | succ p ih =>
    have w : crossAt d a i k + 1/8 ≤ t := by
      have g : (0:ℝ) ≤ p := by positivity
      unfold crossAt stamp at *
      rcases hd with rfl|rfl <;> norm_num at q ⊢ <;> linarith
    have y (x) (v : Adj (axes d) i x) : stamp d a x (k+1) + 2*p ≤ t := by
      have z := abs_le.mp (ha.adj v)
      unfold stamp at *
      rcases hd with rfl|rfl <;> norm_num at q ⊢ <;> linarith
    rw [Nat.succ_add,delta_rec hd ha (w.trans hM) (w.trans hL),chain,show k+((p+1:ℕ):ℤ) = k+1+p by omega]
    unfold lazyStep
    rw [ih (y _ (.inl rfl)),ih (y _ (.inr ⟨_,.inl rfl⟩)),ih (y _ (.inr ⟨_,.inr rfl⟩))]


theorem delta_gradient (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (hR : 0 < R)
    (hM : 4*(R:ℝ)^2+2 ≤ M) (hL : 4*(R:ℝ)^2+2 ≤ L)
    {y : ℝ} (hy : -(1/2:ℝ) ≤ y) (θ : ℝ) (i : Sites d) (j : Fin d) (n : ℕ) :
    let v := phase d a (i,j,true) + y
    let f := difference a h ω θ (M+v) (L+v) (2*R^2+n) (label j 0+1)
    |f (axes d j i) - f i| ≤ 11208*H/R := by
  let k := label j 0 + 1
  let v := phase d a (i,j,true) + y
  let t := 4*(R:ℝ)^2+2+v
  have r : t ≤ M+v := by unfold t;linarith
  have s : t ≤ L+v := by unfold t;linarith
  have z (x) (p : Adj (axes d) i x) : stamp d a x k + 2*((2*R^2:ℕ):ℝ) ≤ t := by
    have g := abs_le.mp (ha.adj p)
    have u := z_time hd a i j 0
    rw [Lattice.center,Int.cast_zero,add_zero] at u
    unfold t v
    rw [u]
    unfold stamp crossAt k
    rcases hd with rfl|rfl <;> norm_num <;> linarith
  have l := (abs_nonneg _).trans (hh j)
  dsimp only
  rw [delta_chain hd ha r s (z _ (.inr ⟨_,.inl rfl⟩)),delta_chain hd ha r s (z _ (.inl rfl))]
  exact (chain_grad hd (delta_bound hd ha hh hw hu θ _ _ n _) (by positivity) hR k j i).trans_eq
    (by ring)

end PureHeat.Frequency
