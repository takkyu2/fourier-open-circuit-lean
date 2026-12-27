module

public import Heat.Nearby

/-! Finite data and joint convergence for the physical energy and the unsmoothed ports. -/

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


variable {D H : Finset (Sites d)} {m U R B : ℝ}
open Charges (Reads)

open Stats
variable {f h : Notice d}

def rawRead (t : ℝ) (b : Bool) (v : Sites d) : Notice d :=
  fun l i z => port b (recenter l i v) (mesh (geometry l) z.1.1 0 t z.2)

def unitRead (t : ℝ) (b : Bool) (v : Sites d) : Notice d :=
  fun l i => Response.U (geometry l) t (b,recenter l i v)

def cellRead (t : ℝ) (v : Sites d) : Notice d :=
  fun l i => Lattice.energy (geometry l) (recenter l i v) t

theorem near_raw (hd : dimensions d) (ht : 0 < T) (t : ℝ) (b : Bool) (v : Sites d) :
    Nearby T (rawRead t b v) := by
  have m (l : Size d) (i : SitesOf l) : Measurable (rawRead t b v l i) :=
    (meas_port _ _).comp (mesh_env hd (geometry l) 0 t)
  refine ⟨m,?_,fun x => guarded hd ht x _ b v,?_,(finite_cone hd t).port b v⟩
  · intro l i
    have := prob_angles l
    have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
    exact Response.prod_lp (m l i)
      (fun a => Response.raw_lp hd a.2 ht 0 t (b,recenter l i v))
      (fun a => (Response.raw_ms hd a.2 ht 0 t (b,recenter l i v)).le)
  intro x
  filter_upwards [raw_limit hd x t] with r k z _
  obtain ⟨c,h⟩ := k z b v
  exact ⟨c,tendsto_const_nhds.congr' (Eventually.mono h fun _ k => k.symm)⟩

theorem read_band (hd : dimensions d) (t : ℝ) (b : Bool) (v : Sites d)
    (o : Place d) (y : Row d) :
    let c := sumAt (geometry o.size) (tone (phase d o.clock.1) G t) b (siteMap o v)
    unitRead t b v o.size o.site (o.clock,y o) =
      (1-c)*portAt (travel (t-eps) y) b v o + c*portAt (travel (t+eps) y) b v o := by
  have g := wave_formula hd o.clock.2 t b (siteMap o v) (travel t y o)
  unfold front back travel Lattice.mesh at g
  dsimp only at g
  rw [(o.clock.2.spacing hd).via,(o.clock.2.spacing hd).via] at g
  exact g.2.1


theorem near_unit (hd : dimensions d) (ht : 0 < T) (t : ℝ) (b : Bool) (v : Sites d) :
    Nearby T (unitRead t b v) := by
  refine ⟨fun _ _ => Response.U_meas hd _ _ _,?_,fun x => tame_component hd ht x t b v,?_,?_⟩
  · intro l i
    have := prob_angles l
    exact Response.U_lp hd _ ht (angles l) t (b,recenter l i v)
  · intro x
    filter_upwards [temperature_limit hd x t b v] with r h z hz
    obtain ⟨c,_,k⟩ := (h z hz).1
    exact ⟨c,k⟩
  filter_upwards [(finite_cone hd (t-eps)).port b v,(finite_cone hd (t+eps)).port b v]
    with D a c o y w g
  rw [read_band hd t b v o y,read_band hd t b v o w,a o y w g,c o y w g]

theorem near_cell (hd : dimensions d) (ht : 0 < T) (t : ℝ) (v : Sites d) :
    Nearby T (cellRead t v) :=
  (near_unit hd ht t false v).plus (near_unit hd ht t true v)

end PureHeat.Spatial
