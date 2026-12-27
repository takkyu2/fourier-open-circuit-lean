module

public import Heat.FromTwoCuts

/-! Individual sites draw at most the energy at their incident pairs. -/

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

def Acceptable (F : Gate.State → Gate.State) :=
  ∀ w, clean w → clean (F w) ∧ (F w).1.1 + (F w).1.2 = w.1.1 + w.1.2

theorem accept : Acceptable scatter ∧ Acceptable backward := by
  constructor
  · exact fun w h => ⟨h.scatter_clean,Gate.total w⟩
  exact fun w h => ⟨h.backward_clean,Gate.total (flip w)⟩

def bill (y : Row d) (e : Edge d) (o : Place d) :=
  portAt y false (edgePort false e) o + portAt y true (edgePort true e) o

def allowance (y : Row d) (b : Bool) (v : Sites d) (o : Place d) :=
  portAt y b v o + ∑ p : Kind d, bill y (through b v p) o

theorem charge_cap (k : Acceptable F) (m : Stage S) (a : safe (y o))
    (b : Bool) (v : Sites d) :
    |portAt (advanceRow S F y) b v o| ≤ allowance y b v o := by
  have p (b : Bool) (i : Sites d) : 0 < portAt y b i o := port_pos a _ _
  have q (j : Kind d) : 0 ≤ bill y (through b v j) o :=
    (add_pos (p _ _) (p _ _)).le
  unfold allowance
  by_cases f : ∃ j, link o (through b v j) ∈ S o
  · obtain ⟨j,h⟩ := f
    rw [chosen j h m]
    refine le_add_of_nonneg_of_le (p _ _).le (le_trans ?_
      (single_le_sum (fun i _ => q i) (mem_univ j)))
    let e := through b v j
    have r : clean (lookup y e o) := a.edge _ _
    obtain ⟨c,w⟩ := k _ r
    have t : bill y e o = (F (lookup y e o)).1.1 + (F (lookup y e o)).1.2 := by
      rw [w,lookup_eq];rfl
    rw [t]
    have g := c.1.1
    have i := c.1.2.1
    change |coord b (F (lookup y e o))| ≤ _
    cases b
    · change |(F _).1.1| ≤ _
      rw [abs_of_pos g];exact le_add_of_nonneg_right i.le
    change |(F _).1.2| ≤ _
    rw [abs_of_pos i];exact le_add_of_nonneg_left g.le
  push Not at f
  rw [unchanged f,abs_of_pos (p _ _)]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => q i)

end PureHeat.Spatial
