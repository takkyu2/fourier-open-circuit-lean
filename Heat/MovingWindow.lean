module

public import Heat.StableStep

/-! Almost sure local agreement at arbitrary times in both directions. -/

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

def scheduleAt (r t u : ℝ) : Events d := fun o => active (zone o r) t u

theorem is_stage (hd : dimensions d) (hu : u ≤ t+step) (r : ℝ) :
    Stage (d:=d) (scheduleAt r t u) :=
  fun o => ((dial o r).2.spacing hd).active_matching hu

theorem forward (hd : dimensions d) (h : t ≤ u) (k : u ≤ t+step) (r : ℝ) (y : Row d) :
    moveBy r t u y = advanceRow (scheduleAt r t u) scatter y := by
  funext o
  rw [moveBy,Lattice.mesh,((dial o r).2.spacing hd).run h k];rfl

theorem reverse (hd : dimensions d) (h : t ≤ u) (k : u ≤ t+step) (r : ℝ) (y : Row d) :
    moveBy r u t y = advanceRow (scheduleAt r t u) backward y := by
  funext o
  exact Charges.past ((dial o r).2.spacing hd) h k (y o)

theorem via (hd : dimensions d) (r t u s : ℝ) (y : Row d) :
    moveBy r u s (moveBy r t u y) = moveBy r t s y := by
  funext o
  exact ((dial o r).2.spacing hd).via _ _ _ _

def Preserves (x : Relative d) (r t u : ℝ) :=
  ∀ y : Row d, Agrees x y → Agrees x (moveBy r t u y)

theorem Preserves.append (hd : dimensions d) (p : Preserves x r t u) (q : Preserves x r u s) :
    Preserves x r t s := by
  intro y a
  rw [← via hd r t u]
  exact q _ (p _ a)

theorem two_way (hd : dimensions d) (x : Relative d) (hu : t ≤ u) :
    ∀ᵐ r ∂uniformTime, Preserves x r t u ∧ Preserves x r u t := by
  refine byIntervals (fun t u => ∀ᵐ r ∂uniformTime, Preserves x r t u ∧ Preserves x r u t)
    ?_ ?_ hu
  · intro t u h k
    filter_upwards [eventually_action x t u] with r p
    constructor
    · intro y a
      rw [forward hd h k]
      exact a.next (is_stage hd k r) p _
    intro y a
    rw [reverse hd h k]
    exact a.next (is_stage hd k r) p _
  intro t u s _ _ m n
  filter_upwards [m,n] with r p q
  exact ⟨p.1.append hd q.1,q.2.append hd p.2⟩

theorem move_agrees (hd : dimensions d) (x : Relative d) (t u : ℝ) :
    ∀ᵐ r ∂uniformTime, Preserves x r t u := by
  rcases le_total t u with h|h
  · exact (two_way hd x h).mono fun _ h => h.1
  exact (two_way hd x h).mono fun _ h => h.2

end PureHeat.Spatial
