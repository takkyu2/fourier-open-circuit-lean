module

public import Heat.SpinTest
public import Heat.Weave

/-! Finite dependence of every tape and momentum, uniformly over all admissible lifts. -/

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

open Charges (Sector actualLaw Actual)
variable {f g : Observable d}

variable {D H : Finset (Sites d)} {m U R B : ℝ}
open Charges (Reads)

def patchAt (o : Place d) (D : Finset (Sites d)) := (D.image (siteMap o) : Set (SitesOf o.size))

def shared (o : Place d) (D : Finset (Sites d)) (y w : Row d) :=
  (∀ i ∈ patchAt o D, (y o).1.1 i = (w o).1.1 i ∧ (y o).1.2 i = (w o).1.2 i) ∧
  (∀ e : Wire o.size, e.1 ∈ patchAt o D →
    (y o).2.1 e = (w o).2.1 e ∧ (y o).2.2 e = (w o).2.2 e)

def finiteRead {A : Type} (f : Row d → Place d → A) :=
  ∀ᶠ D in atTop, ∀ o y w, shared o D y w → f y o = f w o

def travel (t : ℝ) (y : Row d) : Row d :=
  fun o => mesh (geometry o.size) o.clock.1 0 t (y o)

structure SmallCone (d : ℕ) (t : ℝ) : Prop where
  port : ∀ (b : Bool) (v : Sites d), finiteRead (fun y => portAt (travel t y) b v)
  tape : ∀ (e : Edge d), finiteRead (fun y o => (lookup (travel t y) e o).2)

theorem SmallCone.pair (h : SmallCone d t) (e : Edge d) :
    finiteRead (fun y => lookup (travel t y) e) := by
  filter_upwards [h.port false (edgePort false e),h.port true (edgePort true e),h.tape e]
    with D a b c o y w p
  refine Prod.ext ?_ (c o y w p)
  rw [lookup_eq,lookup_eq,a o y w p,b o y w p]

theorem zero_cone (hd : dimensions d) : SmallCone d 0 := by
  have z (y : Row d) : travel 0 y = y := by
    funext o
    exact (o.clock.2.spacing hd).route_self _ _
  constructor
  · intro b v
    filter_upwards [eventually_ge_atTop ({v} : Finset (Sites d))] with D h o y w p
    have k := p.1 (siteMap o v) (mem_image_of_mem _ (h (mem_singleton_self _)))
    rw [z,z]
    cases b
    · exact k.1
    · exact k.2
  intro e
  filter_upwards [eventually_ge_atTop ({e.1} : Finset (Sites d))] with D h o y w p
  have k := p.2 (link o e) (mem_image_of_mem _ (h (mem_singleton_self _)))
  rw [z,z]
  exact Prod.ext k.1 k.2


theorem SmallCone.step (h : SmallCone d t) (m : Stage S)
    (e : ∀ y : Row d, travel u y = advanceRow S F (travel t y)) :
    SmallCone d u := by
  constructor
  · intro b v
    have p : ∀ᶠ D in atTop, ∀ j : Kind d, ∀ o y w, shared o D y w →
        lookup (travel t y) (through b v j) o = lookup (travel t w) (through b v j) o :=
      eventually_all.mpr fun j => h.pair (through b v j)
    filter_upwards [p,h.port b v] with D a k o y w g
    rw [e,e]
    by_cases r : ∃ j, link o (through b v j) ∈ S o
    · obtain ⟨j,mj⟩ := r
      rw [chosen j mj m,chosen j mj m,a j o y w g]
    push Not at r
    rw [unchanged r,unchanged r,k o y w g]
  intro f
  filter_upwards [h.pair f] with D a o y w g
  rw [e,e]
  have c := a o y w g
  by_cases j : link o f ∈ S o
  · have p (z : Row d) : lookup (advanceRow S F z) f o = F (lookup z f o) :=
      (m o).get_update _ F j
    rw [p,p,c]
  simpa [lookup,advanceRow,Wiring.get,Wiring.update,j] using congrArg Prod.snd c

theorem reach (hd : dimensions d) (h : t ≤ u) : SmallCone d t ↔ SmallCone d u := by
  refine byIntervals (fun t u => SmallCone d t ↔ SmallCone d u) ?_
    (fun _ _ _ _ _ p q => p.trans q) h
  intro t u a b
  let S : Events d := fun o => active (phase d o.clock.1) t u
  have m : Stage S := fun o => (o.clock.2.spacing hd).active_matching b
  constructor
  · intro p
    apply p.step (F:=scatter) m
    intro y
    funext o
    simp only [advanceRow, travel, Lattice.mesh]
    rw [← (o.clock.2.spacing hd).via 0 t u,
      (o.clock.2.spacing hd).run a b]
  intro p
  apply p.step (F:=backward) m
  intro y
  funext o
  simp only [advanceRow, travel, Lattice.mesh]
  rw [← (o.clock.2.spacing hd).via 0 u t]
  exact Charges.past (o.clock.2.spacing hd) a b _

theorem finite_cone (hd : dimensions d) (t : ℝ) : SmallCone d t := by
  rcases le_total 0 t with h|h
  · exact (reach hd h).mp (zero_cone hd)
  exact (reach hd h).mpr (zero_cone hd)

end PureHeat.Spatial
