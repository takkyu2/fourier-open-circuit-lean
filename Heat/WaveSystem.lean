module

public import Heat.WaveSource

/-! A two-layer equation in the phase of a complete pulse. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

theorem solve_beat (hd : dimensions d) (a : Sites d → ℝ) (h : Fin d → ℝ)
    (k : ℤ) (ω β : ℝ) (n : ℕ) :
    Beats (fun θ => solve a h k (wave ω θ) n) β := by
  induction n generalizing k with
  | zero =>
    intro θ i
    change (0:ℝ)-0 = 2*sin β *0
    ring
  | succ n ih =>
    intro θ i
    have l := ih (k+1) θ i
    have m := ih (k+1) θ (axes d (axis d k) i)
    have r := ih (k+1) θ ((axes d (axis d k)).symm i)
    dsimp only at l m r ⊢
    simp only [solve_rec hd,lazyStep,sender]
    linear_combination (2*l+m+r)/4 +
      h (axis d k) / 4 * (beats_wave ω θ β (-crossAt d a i k) -
        beats_wave ω θ β (-crossAt d a ((axes d (axis d k)).symm i) k))

theorem solve_shift (hd : dimensions d) (a : Sites d → ℝ) (h : Fin d → ℝ)
    (k : ℤ) (ω θ : ℝ) (n : ℕ) :
    solve a h (k+2) (wave ω θ) n = solve a h k (wave ω (θ+ω*(2/d))) n := by
  induction n generalizing k with
  -- At depth zero the source is not read. Compare both sides to the zero
  -- function so the kernel never has to compare the two pulse integrals.
  | zero =>
    have z (m : ℤ) (W : ℝ → ℝ) : solve a h m W 0 = 0 := rfl
    exact (z _ _).trans (z _ _).symm
  | succ n ih =>
    have q (x) : -crossAt d a x (k+2) = -crossAt d a x k - 2/d := by
      unfold crossAt;push_cast;ring
    ext i
    simp only [solve_rec hd,sender,q,wave_translate,period_axis hd,show k+2+1=k+1+2 by ring,ih]

theorem solve_step (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 ≤ ω) (k : ℤ) (θ : ℝ) (n : ℕ) (i : Sites d) :
    |solve a h k (wave ω θ) n i - chain (solve a h (k+1) (wave ω θ) n) 1 k i| ≤ ω*H/2 := by
  have y := solve_inc hd ha hh hw k θ n i
  rw [solve_rec hd] at y
  rw [chain,chain,abs_le]
  constructor <;> linarith [abs_le.mp y,abs_le.mp (source_bound ha hh hw k θ i)]

theorem solve_approx (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 ≤ ω) (k : ℤ) (n : ℕ) :
    Approx k (fun θ => solve a h k (wave ω θ) n) (ω*(2/d)) (ω*H) := by
  intro θ i
  have w := chain_gap (solve_step hd ha hh hw (k+1) θ n) 1 k i
  rw [show k+1+1=k+2 by ring,solve_shift hd] at w
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (solve_step hd ha hh hw k θ n i) w).trans_eq (by ring))


theorem solve_bound (hd : dimensions d) (ha : short (axes d) a) (hh : ∀ j, |h j| ≤ H)
    (hw : 0 < ω) (hu : ω ≤ 1/2) (k : ℤ) (n : ℕ) (θ : ℝ) :
    Bdd (solve a h k (wave ω θ) n) (700*H) := by
  have p : ω ≤ ω*(2/d) ∧ ω*(2/d) ≤ 1 := by
    rcases hd with rfl|rfl <;> norm_num <;> (try constructor) <;> linarith
  have hs : ω/2 ≤ sin (ω*(2/d)) :=
    (show ω/2 ≤ ω*(2/d)/2 by linarith [p.1]).trans (sin_lower (hw.le.trans p.1) p.2)
  exact resolve hd hw (by linarith) hs ((abs_nonneg _).trans (hh (axis d k)))
    (raw_bound hd ha hh hw.le k n) (solve_beat hd _ _ _ _ _ _) (solve_approx hd ha hh hw.le k n) θ

theorem forecast_zero (hd : dimensions d) (ha : short (axes d) a)
    (h : Fin d → ℝ) (ω θ : ℝ) {q : Stats.Port (Sites d)} (p : M+eps ≤ tick (axes d) a k q)
    (n : ℕ) : forecast (axes d) a h 0 (front ω θ M) 0 n k q = 0 := by
  induction n generalizing k q with
  | zero => rfl
  | succ n ih =>
    have z (v) := ih (k:=k+1) (q:=Stats.node (wiring (axes d)) (visit (axes d) k q) v)
      (by linarith [tick_next hd ha q k v,step_pos])
    have l := z false
    have r := z true
    simp only [Stats.node,Bool.false_eq_true,↓reduceIte] at l r
    rw [grow_zero,l,r,front_early (by linarith)]
    ring

theorem next_zero (hd : dimensions d) (ha : short (axes d) a)
    {y : Sites d} (q : Adj (axes d) i y)
    (p : M ≤ crossAt d a i k + 1/8) (n : ℕ) :
    solve a h (k+1) (front ω θ M) n y = 0 := by
  apply forecast_zero hd ha
  rw [even_tick hd]
  have r := abs_le.mp (ha.adj q)
  unfold stamp crossAt eps at *
  rcases hd with rfl|rfl <;> norm_num at * <;> linarith

end PureHeat.Frequency
