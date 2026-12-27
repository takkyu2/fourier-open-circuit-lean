module

public import Heat.Track

/-! Cross correlations with a disjoint later pulse band. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

def jump (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (W : ℝ → ℝ)
    (e : Links X d) (m : ℤ) (t : ℝ) (n : ℕ) :=
  let q := forecast b a h 0 W t n (index e m + 1)
  (q (B (wiring b) e) - q (A (wiring b) e))/2

theorem jump_difference (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ)
    (q : center a e m ∈ Set.Ioc (r-eps) (r+eps))
    (l : r+eps ≤ t-eps) (k : t+eps ≤ r-eps+n*step) :
    backTest hd ha h 0 t n (r-eps) (A (wiring b) e) -
    backTest hd ha h 0 t n (r+eps) (A (wiring b) e) =
    jump b a h g e m t n := by
  have w := back_step hd ha h 0 (by linarith [eps_pos]) (eps_step r) l k
  erw [w,show A (wiring b) e = node (wiring b) e false from rfl,
    wash_on (matching hd ha r) (show e ∈ inside a d r from ⟨m,q⟩),
    average_after hd ha h 0 q (eps_step r),backTest,(current_visit hd ha q (eps_step r) false).2]
  rw [show node (wiring b) e false = A (wiring b) e from rfl]
  unfold jump Stats.average
  ring

theorem far [Fintype X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (q : center a e m ∈ Set.Ioc (r-eps) (r+eps))
    (l : r+eps ≤ t-eps) (k : t+eps ≤ r-eps+n*step) :
    cov (thermal X d T) (onTrack b a e r) (path b a h t) =
      T^2 * jump b a h g e m t n := by
  have y (v) : MemLp (fun z => tag T (A (wiring b) e) (mesh b a 0 v z)) 2
      (thermal X d T) := (tag_lp ht _).comp_measurePreserving ((ha.spacing hd).mp ht _ _)
  have he : e ∈ inside a d r := ⟨m,q⟩
  rw [funext (track_split hd ha ht he),cov_mul_left,
    cov_sub_left (y _) (y _) (path_L2 hd ha ht h t),tag_path hd ha ht,tag_path hd ha ht,
    tag_current hd ha ht h (by linarith [eps_pos]) k,
    tag_current hd ha ht h l (n:=n) (by linarith [eps_pos]),jump_difference hd ha h q l k]

end PureHeat.Reply
