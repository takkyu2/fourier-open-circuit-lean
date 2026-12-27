module

public import Heat.TagCurrent

/-! One-port formulas for current and physical energy, including imperfectly mixed endpoints. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

variable [Fintype X]

theorem back_atom (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (c : Coeff X) (l : u ≤ t-eps) (k : t+eps ≤ u+n*step) (i : Port X) :
    pairing (damp b a t c + force b a h t) (tagTrace T b a u i (t-eps)) =
      backTest hd ha h c t n u i := by
  rw [← finish hd ha h c t (n:=n) (by linarith),back_pair hd ha h c
    (advancing hd ha ht u i) le_rfl l le_rfl k,starts hd ha ht,pair_atom]

theorem tag_current (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (l : u ≤ t-eps) (k : t+eps ≤ u+n*step) (i : Port X) :
    cov (thermal X d T) (tag T i) (fromCut b a h u t) =
      backTest hd ha h 0 t n u i := by
  have e : damp b a t 0 = 0 := by ext; simp [damp,partialAvg,wash]
  rw [tag_pair hd ha ht h l,← back_atom hd ha ht h 0 l k,e,zero_add]

theorem tag_energy (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (c : Coeff X) (l : u ≤ t-eps) (k : t+eps ≤ u+n*step) (i : Port X) :
    pairing c (answer T b a u t i) = backTest hd ha 0 c t n u i := by
  have e : force b a 0 t = 0 := by
    ext i
    simp [force,shade,multiplier,drive]
  rw [answer_forward hd ha ht l,← back_atom hd ha ht 0 c l k,e,add_zero]

end PureHeat.Reply
