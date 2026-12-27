module

public import Heat.WindowBound
public import Heat.LimitsAtSites

/-! Temperature-independent readings are controlled in L² of the common initial sample. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

open Charges (Lift Wire Gas Edge uniformTime)
open Band Gate
variable {o : Place d} {e : Edge d}

variable {z : Input d}

variable {y : Row d} {S : Events d} {F : Gate.State → Gate.State}

variable {q : ℝ} {p : Place d → ℝ}

theorem tame_component (hd : dimensions d) (ht : 0 < T) (x : Relative d)
    (t : ℝ) (b : Bool) (v : Sites d) :
    Tame x T (fun o r z => componentAt z r t b v o) := by
  apply ((guarded hd ht x (t-eps) b v).plus (guarded hd ht x (t+eps) b v)).controls
  intro o r z hz
  have a := mesh_safe hd (dial o r).2 0 t (restrict_safe o hz)
  have g := component_le hd (dial o r).2 a b (siteMap o v) t
  unfold front back Lattice.mesh at g
  rw [((dial o r).2.spacing hd).via,((dial o r).2.spacing hd).via] at g
  rw [abs_of_pos (show 0 < componentAt z r t b v o from
    component_pos hd (dial o r).2 a _ _ _)]
  exact g.trans (le_abs_self _)

theorem tame_spin (hd : dimensions d) (ht : 0 < T) (x : Relative d)
    (t : ℝ) (v : Sites d) : Tame x T (fun o r z => spinAt z r t v o) := by
  obtain ⟨L,u,k⟩ := smoothBound
  apply ((tame_const ht x 1).plus (((guarded hd ht x (t-eps) true v).plus
    (guarded hd ht x (t+eps) true v)).scale (speedConst L))).controls
  intro o r z hz
  have a := mesh_safe hd (dial o r).2 0 t (restrict_safe o hz)
  have g := speed_bound hd (dial o r).2 a u k (siteMap o v)
    ((noise o z).2 (siteMap o v)) t
  unfold front back Lattice.mesh at g
  rw [((dial o r).2.spacing hd).via,((dial o r).2.spacing hd).via] at g
  have h : spinAt z r t v o ^ 2 ≤ speedConst L *
      (rawAt z r (t-eps) true v o + rawAt z r (t+eps) true v o) := by
    rw [spinAt,vel,ite_eq_left (restrict_safe o hz)]
    exact g
  apply le_trans _ (le_abs_self _)
  nlinarith [sq_nonneg (|spinAt z r t v o| - 1),sq_abs (spinAt z r t v o)]

end PureHeat.Spatial
