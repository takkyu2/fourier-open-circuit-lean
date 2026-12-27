module

public import Heat.ChainTools

/-! Estimates for a bounded oscillation after averaging. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

omit [NeZero d] in
theorem lazy_still (j : Fin d) (h : Bdd (Lattice.diff j 1 (Lattice.diff j 1 f)) M)
    (i : Sites d) : |lazyStep (axes d) j f i - f i| ≤ M/4 := by
  have y := h ((axes d j).symm i)
  simp only [Lattice.diff,shift_succ,shift_zero,Equiv.apply_symm_apply] at y
  rw [lazyStep,abs_le]
  constructor <;> linarith [abs_le.mp y]

abbrev spanSteps (R : ℕ) := 2*R^2+2*R^2

theorem smoothed (hd : dimensions d) (hf : Bdd f A) (hA : 0 ≤ A) (hR : 0 < R)
    (k : ℤ) (i : Sites d) :
    |chain (chain f (spanSteps R) k) 2 k i - chain f (spanSteps R) k i| ≤
      8*A/(R:ℝ)^2 := by
  let F := chain f (spanSteps R) k
  have p (j : Fin d) := lazy_still j (twice hd hf hA hR k j)
  have q := chain_gap (p (axis d (k+1))) 1 k i
  change |lazyStep (axes d) (axis d k) (lazyStep (axes d) (axis d (k+1)) F) i -
    lazyStep (axes d) (axis d k) F i| ≤ _ at q
  change |lazyStep (axes d) (axis d k) (lazyStep (axes d) (axis d (k+1)) F) i - F i| ≤ _
  have u : |lazyStep (axes d) (axis d k) F i - F i| ≤ 16*A/(R:ℝ)^2/4 := p _ _
  refine (abs_sub_le _ _ _).trans ((add_le_add q u).trans_eq (by ring))

variable {F : ℝ → Sites d → ℝ} {β : ℝ}

def Beats (F : ℝ → Sites d → ℝ) (β : ℝ) :=
  ∀ θ i, F (θ+β) i - F (θ-β) i = 2*sin β * F (θ+π/2) i

def Approx (k : ℤ) (F : ℝ → Sites d → ℝ) (β M : ℝ) :=
  ∀ θ i, |F θ i - chain (F (θ+β)) 2 k i| ≤ M

omit [NeZero d] in
theorem Beats.phase (p : Beats F β) (θ : ℝ) :
    (fun i => 1 * F (θ + β) i + (-1:ℝ) * F (θ - β) i) =
      (fun i => 2*sin β * F (θ+π/2) i + 0 * F (θ+π/2) i) := by
  ext i; linarith [p θ i]

theorem Beats.mean (p : Beats F β) (k : ℤ) (n : ℕ) :
    Beats (fun θ => chain (F θ) n k) β := by
  intro θ i
  have y := congrArg (fun f => chain f n k i) (p.phase θ)
  simp only [chain_axpy] at y
  simp only [one_mul,neg_one_mul,zero_mul,add_zero,← sub_eq_add_neg] at y
  exact y

theorem Approx.mean (hd : dimensions d) (q : Approx k F β M) (n : ℕ) :
    Approx k (fun θ => chain (F θ) (2*n) k) β M := by
  intro θ i
  have p := chain_gap (q θ) (2*n) k i
  dsimp
  rw [left_two hd]
  rwa [right_two hd] at p


theorem Approx.advance (hd : dimensions d) (q : Approx k F β M) (n : ℕ)
    (θ : ℝ) (i : Sites d) :
    |F θ i - chain (F (θ+n*β)) (2*n) k i| ≤ n*M := by
  induction n generalizing θ i with
  | zero => simp [chain]
  | succ n ih =>
    have y := chain_gap (ih (θ+β)) 2 k i
    rw [left_two hd] at y
    rw [show 2*(n+1) = 2*n+2 by omega,show θ+((n+1:ℕ):ℝ)*β = θ+β+n*β by push_cast;ring]
    exact (abs_sub_le _ _ _).trans ((add_le_add (q θ i) y).trans_eq (by push_cast;ring))

omit [NeZero d] in
theorem Beats.norm (hw : ω/2 ≤ sin β)
    (h : Beats F β) (q : ∀ θ i, |F θ i - F (θ+β) i| ≤ M) (θ : ℝ) (i : Sites d) :
    ω * |F θ i| ≤ 2*M := by
  let r := θ - π/2
  have m : r+π/2 = θ := by unfold r;ring
  have f := h r i
  rw [m] at f
  have v := q (r-β) i
  rw [sub_add_cancel,abs_sub_comm] at v
  have u := q r i
  rw [abs_sub_comm] at u
  have y := (abs_sub_le _ _ _).trans (add_le_add u v)
  rw [f,abs_mul] at y
  exact (mul_le_mul_of_nonneg_right
    ((show ω ≤ 2*sin β by linarith).trans (le_abs_self _)) (abs_nonneg _)).trans
    (y.trans_eq (two_mul _).symm)

end PureHeat.Frequency
