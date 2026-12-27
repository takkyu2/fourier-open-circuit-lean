module

public import Heat.Upcoming
public import Heat.Forecast

/-! Exact duality with finite backward tests up to the final pulse band. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

theorem g_left : VanishLeft g := fun _ hx => g_off (.inl hx)

def backTest (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ) (c : Coeff X)
    (t : ℝ) (n : ℕ) (u : ℝ) (i : Port X) :=
  forecast b a h c g t n (first hd ha u i) i

theorem next_test (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ) (c : Coeff X)
    (k : t+eps ≤ u+n*step) (i : Port X) :
    backTest hd ha h c t n u i = forecast b a h c g t (n+1) (first hd ha u i) i :=
  (forecast_depth hd ha g_left h c (by linarith [upcoming hd ha u i])).symm

theorem average_after (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ) (c : Coeff X)
    (q : center a e m ∈ Set.Ioc u v) (l : v ≤ u+step) (t : ℝ) (n : ℕ) :
    average (wiring b) e (backTest hd ha h c t n v) =
      average (wiring b) e (forecast b a h c g t n (index e m + 1)) :=
  avg_eq fun p => by rw [backTest,(current_visit hd ha q l p).2]

theorem back_step (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ) (c : Coeff X)
    (p₀ : u ≤ v) (l : v ≤ u+step) (j : v ≤ t-eps) (k : t+eps ≤ u+n*step) :
    backTest hd ha h c t n u =
      wash (wiring b) (active (phase d a) u v) (backTest hd ha h c t n v) := by
  apply wash_unique ((ha.spacing hd).active_matching l)
  · rintro e ⟨m,q⟩ p
    change center a e m ∈ Set.Ioc u v at q
    have z : eps ≤ t-center a e m := by linarith [q.2]
    rw [next_test hd ha h c k,(current_visit hd ha q l p).1,advance,tick_node,at_node,
      G_right z, g_off (.inr z),average_after hd ha h c q l]
    ring
  · intro i hi
    rw [backTest,backTest,first_same hd ha p₀ hi]

theorem back_pair [Fintype X] (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ)
    (c : Coeff X) {q : ℝ → Coeff X} (hq : Solves b a r q)
    (g₀ : r ≤ u) (l : u ≤ v) (j : v ≤ t-eps) (k : t+eps ≤ u+n*step) :
    pairing (backTest hd ha h c t n v) (q v) =
      pairing (backTest hd ha h c t n u) (q u) := by
  suffices r ≤ u → v ≤ t-eps → t+eps ≤ u+n*step → _ from this g₀ j k
  refine byIntervals (fun u v => r ≤ u → v ≤ t-eps → t+eps ≤ u+n*step →
    pairing (backTest hd ha h c t n v) (q v) = pairing (backTest hd ha h c t n u) (q u)) ?_ ?_ l
  · intro u v a f g e p
    obtain ⟨y,z⟩ := hq u v g a f
    have m := (ha.spacing hd).active_matching f
    rw [wash_unique m y z,wash_self m,back_step hd ha h c a f e p]
  · intro u s v a f x y g e p
    exact (y (g.trans a) e (by linarith)).trans (x g (f.trans e) p)

end PureHeat.Reply
