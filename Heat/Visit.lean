module

public import Heat.TagLimit

/-! Integer numbering of events on a port, including both wires at a crossing. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}

def which (k : ℤ) := decide (k%2 = 1)

def visit (b : Moves X d) (k : ℤ) (i : Port X) :=
  wire b i.1 i.2 (axis d (k/2)) (which k)

def year (d : ℕ) [NeZero d] (k : ℤ) := turn d (k/2)

theorem idx (b : Moves X d) (k : ℤ) (i : Port X) :
    index (visit b k i) (year d k) = k := by
  simp only [index,visit,wire,year,label_axis,which,decide_eq_true_eq]
  split <;> omega

omit [NeZero d] in
theorem index_rec (e : Links X d) (m : ℤ) :
    index e m / 2 = label e.2.1 m ∧ which (index e m) = e.2.2 := by
  rcases e with ⟨i,j,p⟩
  cases p <;> simp [index,which]
  omega

theorem at_node (b : Moves X d) (e : Links X d) (m : ℤ) (p : Bool) :
    visit b (index e m) (node (wiring b) e p) = e := by
  rw [visit,(index_rec e m).1,(index_rec e m).2,axis_label,node_eq,wire_end]

theorem year_index (e : Links X d) (m : ℤ) : year d (index e m) = m := by
  rw [year,(index_rec e m).1]
  exact (label_inj (label_axis (label e.2.1 m))).2

def tick (b : Moves X d) (a : X → ℝ) (k : ℤ) (i : Port X) :=
  center a (visit b k i) (year d k)

theorem own (b : Moves X d) (k : ℤ) (i : Port X) :
    node (wiring b) (visit b k i) i.1 = i := by rw [node_eq,visit,end_wire]

theorem tick_node (b : Moves X d) (a : X → ℝ) (e : Links X d) (m : ℤ) (p : Bool) :
    tick b a (index e m) (node (wiring b) e p) = center a e m := by
  rw [tick,at_node,year_index]

theorem tick_strict (hd : dimensions d) (ha : short b a) (i : Port X) (h : k < l) :
    tick b a k i + step < tick b a l i :=
  ha.earlier hd (side:=i.1) (by simp [visit]) (by rwa [idx,idx])

theorem tick_next (hd : dimensions d) (ha : short b a) (i : Port X) (k : ℤ) (p : Bool) :
    tick b a k i + step < tick b a (k+1) (node (wiring b) (visit b k i) p) := by
  have e := tick_node b a (visit b k i) (year d k) p
  rw [idx] at e
  exact (show _ = _ from congrArg (·+step) e.symm).trans_lt
    (tick_strict hd ha _ (by omega : k < k+1))

end PureHeat.Reply
