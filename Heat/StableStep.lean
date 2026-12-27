module

public import Heat.PathStable

/-! Agreement through every incident update and the unhit case. -/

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

abbrev Kind (d : ℕ) := Fin d × Bool
def through (b : Bool) (v : Sites d) (p : Kind d) := localWire (axes d) b v p
def advanceRow (S : Events d) (F : Gate.State → Gate.State) (y : Row d) : Row d :=
  fun o => (wiring (geometry o.size)).update (S o) F (y o)

def Stage (S : Events d) := ∀ o, (wiring (geometry o.size)).Matching (S o)
def Known (x : Relative d) (S : Events d) := ∀ e, Settles x (fun o => link o e ∈ S o)

def coord (b : Bool) (w : Gate.State) := if b then w.1.2 else w.1.1

theorem edge_eq (o : Place d) (b : Bool) (v : Sites d) (p : Kind d) :
    link o (through b v p) = localWire (geometry o.size) b (siteMap o v) p :=
  (cover_shift o.size o.site).edge b v p.1 p.2

theorem chosen (p : Kind d) (H : link o (through b v p) ∈ S o) (m : Stage S) :
    portAt (advanceRow S F y) b v o = coord b (F (lookup y (through b v p) o)) := by
  have k := (m o).get_update (y o) F H
  rw [← show (wiring (geometry o.size)).get (advanceRow S F y o)
    (link o (through b v p)) = F (lookup y (through b v p) o) from k]
  rw [edge_eq,portAt]
  have e := end_wire (geometry o.size) b (siteMap o v) p.1 p.2
  cases b <;> simp only [coord,Wiring.get,port,Bool.false_eq_true,ite_false,ite_true]
  · exact congrArg _ (show (wiring (geometry o.size)).src
      (localWire (geometry o.size) false (siteMap o v) p) = siteMap o v from e).symm
  · exact congrArg _ (show (wiring (geometry o.size)).dst
      (localWire (geometry o.size) true (siteMap o v) p) = siteMap o v from e).symm

theorem unchanged (H : ∀ p, link o (through b v p) ∉ S o) :
    portAt (advanceRow S F y) b v o = portAt y b v o := by
  have n : ¬Wiring.onPort (endAt (geometry o.size) b) (S o) (siteMap o v) := by
    rintro ⟨f,h,g⟩
    apply H f.2
    rw [edge_eq,localWire,← g,wire_end]
    exact h
  cases b
  · exact Wiring.off_src (y o) F n
  · exact Wiring.off_dst (y o) F n


theorem Agrees.next_port (h : Agrees x y) (m : Stage S) (k : Known x S)
    (F : Gate.State → Gate.State) (b : Bool) (v : Sites d) :
    Settles x (portAt (advanceRow S F y) b v) := by
  choose u g using (fun p => k (through b v p))
  by_cases q : ∃ p, u p
  · obtain ⟨p,hp⟩ := q
    obtain ⟨w,r⟩ := h.pair (through b v p)
    refine ⟨coord b (F w),?_⟩
    filter_upwards [g p,r] with o ho e
    exact (chosen p (ho.mpr hp) m).trans (by rw [e])
  push Not at q
  obtain ⟨a,p⟩ := h.port b v
  refine ⟨a,?_⟩
  filter_upwards [eventually_all.mpr g,p] with o u d
  exact (unchanged fun i c => q i ((u i).mp c)).trans d

theorem Agrees.next (h : Agrees x y) (m : Stage S) (k : Known x S)
    (F : Gate.State → Gate.State) : Agrees x (advanceRow S F y) := by
  refine ⟨h.next_port m k F,?_⟩
  intro e
  obtain ⟨P,g⟩ := k e
  obtain ⟨a,r⟩ := h.pair e
  by_cases p : P
  · refine ⟨(F a).2,?_⟩
    filter_upwards [g,r] with o ho z
    have b : lookup (advanceRow S F y) e o = F (lookup y e o) :=
      (m o).get_update _ F (ho.mpr p)
    rw [b,z]
  refine ⟨a.2,?_⟩
  filter_upwards [g,r] with o ho z
  have s : link o e ∉ S o := fun f => p (ho.mp f)
  rw [← z]
  simp [lookup,advanceRow,Wiring.get,Wiring.update,s]

end PureHeat.Spatial
