module

public import Heat.StableHits
public import Heat.SamplingGrid

/-! Agreement of a growing window of actual two-sided section data. -/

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

abbrev Row (d : ℕ) := (o : Place d) → Gas o.size
abbrev Events (d : ℕ) := (o : Place d) → Set (Wire o.size)

def portAt (y : Row d) (b : Bool) (v : Sites d) (o : Place d) :=
  port b (siteMap o v) (y o)

def lookup (y : Row d) (e : Edge d) (o : Place d) :=
  (wiring (geometry o.size)).get (y o) (link o e)

def moveBy (r t u : ℝ) (y : Row d) : Row d :=
  fun o => mesh (geometry o.size) (dial o r).1 t u (y o)

def startAt (z : Input d) : Row d := fun o => (noise o z).1

structure Agrees (x : Relative d) (y : Row d) : Prop where
  port : ∀ b v, Settles x (portAt y b v)
  tape : ∀ e, Settles x (fun o => (lookup y e o).2)

theorem starts (x : Relative d) (z : Input d) : Agrees x (startAt z) := by
  constructor
  · intro b v
    refine ⟨port b v z.1,?_⟩
    filter_upwards [index_eventually v x] with o h
    cases b <;> simp [portAt,Circuit.port,startAt,noise,restrictGas,h]
  intro e
  refine ⟨((z.1.2.1 e),(z.1.2.2 e)),?_⟩
  filter_upwards [back_eventually e x] with o h
  simp [lookup,Wiring.get,startAt,noise,restrictGas,h]

def edgePort (b : Bool) (e : Edge d) := endAt (axes d) b e

theorem project_end (o : Place d) (b : Bool) (e : Edge d) :
    siteMap o (edgePort b e) = endAt (geometry o.size) b (link o e) :=
  (cover_shift o.size o.site).endpt e b

theorem lookup_eq (y : Row d) (e : Edge d) (o : Place d) :
    (lookup y e o).1 =
      (portAt y false (edgePort false e) o, portAt y true (edgePort true e) o) := by
  rw [portAt,portAt,project_end,project_end];rfl

variable {y : Row d}

theorem Agrees.pair (p : Agrees x y) (e : Edge d) : Settles x (lookup y e) := by
  obtain ⟨a,k⟩ := p.port false (edgePort false e)
  obtain ⟨b,r⟩ := p.port true (edgePort true e)
  obtain ⟨c,q⟩ := p.tape e
  refine ⟨((a,b),c),?_⟩
  filter_upwards [k,r,q] with o u v w
  exact Prod.ext ((lookup_eq y e o).trans (Prod.ext u v)) w

end PureHeat.Spatial
