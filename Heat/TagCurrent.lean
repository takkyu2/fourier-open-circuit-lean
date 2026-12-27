module

public import Heat.TerminalTest

/-! Equilibrium response of the measured current to one tagged port. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}

variable [Fintype X]

theorem force_pair (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ)
    (c : Coeff X) (t : ℝ) : pairing (force b a h t) c =
      ∑ e, multiplier h a t e * ((c (A (wiring b) e) - c (B (wiring b) e))/2) := by
  rw [pairing,Fintype.sum_prod_type,Fintype.sum_bool,force_sum hd ha h c,
    force_sum hd ha h c,← sum_add_distrib]
  exact sum_congr rfl (fun e _ => by simp only [dir,node,Bool.false_eq_true,↓reduceIte];ring)

def fromCut (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (u t : ℝ)
    (z : PhaseSpace X d) := J b a h t (mesh b a u t z)

theorem fromCut_eq (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ)
    (u t : ℝ) (z : PhaseSpace X d) :
    fromCut b a h u t z = ∑ e,
      multiplier h a t e * transfer (wiring b) e (mesh b a u (t-eps) z) := by
  simp only [fromCut,J,mesh,flux,current,Band.sample (ha.spacing hd),(ha.spacing hd).via,
    multiplier,mul_assoc]

theorem fromCut_lp (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ)
    (u t : ℝ) : MemLp (fromCut b a h u t) 2 (thermal X d T) :=
  (J_stats hd ha ht h t).2.1.comp_measurePreserving ((ha.spacing hd).mp ht _ _)

theorem tag_pair (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ)
    (l : u ≤ t-eps) (i : Port X) :
    cov (thermal X d T) (tag T i) (fromCut b a h u t) =
      pairing (force b a h t) (tagTrace T b a u i (t-eps)) := by
  have := prob_eq X (Links X d) ht
  have q := (stage_tag (X:=X) (E:=Links X d) ht i).run (ha.spacing hd) l
  have f (e : Links X d) : MemLp (fun z => transfer (wiring b) e (mesh b a u (t-eps) z))
      2 (thermal X d T) :=
    (transfer_L2 _ _ ht).comp_measurePreserving ((ha.spacing hd).mp ht _ _)
  rw [funext (fromCut_eq hd ha h u t),
    cov_sum_right univ (tag_lp ht i) (fun e _ => (f e).const_mul _),force_pair hd ha]
  refine sum_congr rfl fun e _ => ?_
  rw [cov_mul_right]
  congr 1
  have y := q.mean_transfer (wiring b) e
  change tagTrace T b a u i (t-eps) (A (wiring b) e) -
    cov (thermal X d T) (tag T i) (fun z => transfer (wiring b) e (mesh b a u (t-eps) z)) =
    1 / 2 * (tagTrace T b a u i (t-eps) (A (wiring b) e) +
    tagTrace T b a u i (t-eps) (B (wiring b) e)) at y
  linarith

end PureHeat.Reply
