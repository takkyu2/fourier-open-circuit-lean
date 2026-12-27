module

public import Heat.Year
public import Heat.Overlap

/-! Finite-lag formula, with both the diagonal pulse and the signed descendant term. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

def after (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ)
    (n : ℕ) (e : Links X d) (v : ℝ) :=
  drive h e * g v + jump b a h g e 0 (phase d a e+v) n

def kernel (b : Moves X d) (a : X → ℝ) (x h : Fin d → ℝ)
    (t : ℝ) (n : ℕ) (e : Links X d) (y : ℝ) :=
  drive x e * g y * after b a h n e (t+y)

theorem track_cov [Fintype X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (q : center a e m ∈ Set.Ioc (r-eps) (r+eps))
    (p : 0 ≤ t) (k : t+2*eps ≤ n*step) :
    cov (thermal X d T) (onTrack b a e r) (path b a h (r+t)) =
      T^2 * after b a h n e (t+(r-center a e m)) := by
  have e' : r+t = phase d a e + (t + (r-center a e m)) + m := by
    unfold Lattice.center;ring
  rw [after,← jump_period b a h g _ _ _ m,← e']
  rcases le_total (r+eps) (r+t-eps) with l|l
  · rw [far hd ha ht h q l (n:=n) (by linarith),g_off (.inr (by linarith [q.2])),mul_zero,zero_add]
  · have w : r+t+eps ≤ r-eps+step := by unfold step eps at *; linarith
    rw [near hd ha ht h q (by linarith) w,jump_early hd ha h g_left (by linarith [q.1]),
      add_zero,show r+t-center a e m = t+(r-center a e m) by ring]

theorem clock_cov [Fintype X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (x h : Fin d → ℝ) (p : 0 ≤ t) (k : t+2*eps ≤ n*step) (r : ℝ) :
    cov (thermal X d T) (path b a x r) (path b a h (r+t)) =
      T^2 * ∑ e, tone (phase d a) (kernel b a x h t n e) r e := by
  rw [funext (path_factor hd ha x r),cov_sum_left univ
    (fun e _ => (track_lp hd ha ht e r).const_mul _) (path_L2 hd ha ht h _),mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [cov_mul_left,multiplier]
  by_cases he : e ∈ inside a d r
  · obtain ⟨m,q⟩ := he
    rw [tone_eq (ha.spacing hd) g q,tone_eq (ha.spacing hd) _ q,track_cov hd ha ht h
      (e:=e) (m:=m) q p k,kernel,Lattice.center]
    ring
  · rw [tone_off _ he,tone_off _ he]
    ring

theorem kernel_support (b : Moves X d) (a : X → ℝ) (x h : Fin d → ℝ)
    (t : ℝ) (n : ℕ) (e : Links X d) : Supported (kernel b a x h t n e) := by
  intro y hy
  simp [kernel,g_off hy]

end PureHeat.Reply
