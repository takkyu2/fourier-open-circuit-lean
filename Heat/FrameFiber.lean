module

public import Heat.PhysicalFrame
public import Heat.CutCharts

/-! A fundamental cell of raw Darboux volume and its slices at fixed clock angles. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Charges (Labels Env Mark)
open Gate (coin)

def fiberSet (a : Circle l) := cube (SitesOf l) ×ˢ {ξ : Gas l | legal ξ} ×ˢ rect a
def mount (a : Circle l) (y : Fiber l) : Frame l := ((a,y.1),y.2)
def scaled (a : Circle l) (y : Fiber l) : Fiber l := (y.1,y.2.1,deploy a y.2.2)

theorem inside_meas (l : Size d) : MeasurableSet (inside l) := by
  have : BorelSpace (Field (SitesOf l)) := inferInstance
  have : BorelSpace (Gas l) := inferInstance
  have : BorelSpace (Drum l) := inferInstance
  have : BorelSpace (Gas l × Drum l) := inferInstance
  exact (measurableSet_Ioo.preimage (show Measurable fun x : Frame l => x.1.1 0 by fun_prop)).inter
    (((cube_meas _).preimage (show Measurable (fun x : Frame l => x.1.2) by fun_prop)).inter (fit_open _).measurableSet)

theorem fiberSet_meas (a : Circle l) : MeasurableSet (fiberSet a) :=
  (cube_meas _).prod ((legal_open l).measurableSet.prod (rect_meas a))

theorem mem_inside (a : Circle l) (y : Fiber l) :
    mount a y ∈ inside l ↔ a ∈ box (geometry l) 0 ∧ y ∈ fiberSet a := by
  change (a 0 ∈ Set.Ioo 0 2 ∧ y.1 ∈ cube (SitesOf l) ∧
      (short (geometry l) a ∧ (∀ b, y.2.2.1 b ∈ Set.Ioo 0 (broad a b) ∧
      y.2.2.2 b ∈ Gate.unit)) ∧ legal y.2.1) ↔
    (a 0 ∈ Set.Ioo 0 2 ∧ short (geometry l) a) ∧
      y.1 ∈ cube (SitesOf l) ∧ legal y.2.1 ∧
      (∀ b, y.2.2.1 b ∈ Set.Ioo 0 (broad a b)) ∧ ∀ b, y.2.2.2 b ∈ Gate.unit
  rw [forall_and]
  tauto

theorem scale_meas (l : Size d) : Measurable (Function.uncurry (scaled (l:=l))) := by
  have m := broad_meas l
  have h : Measurable (fun p : Circle l × Fiber l => dilateCube (broad p.1) p.2.2.2.1) := by
    exact Measurable.of_eval fun i => (((measurable_pi_apply i).comp m).comp measurable_fst).mul
      (show Measurable (fun p : Circle l × Fiber l => p.2.2.2.1 i) by fun_prop)
  exact (show Measurable (fun p : Circle l × Fiber l => p.2.1) by fun_prop).prodMk
    ((show Measurable (fun p : Circle l × Fiber l => p.2.2.1) by fun_prop).prodMk
      (h.prodMk (by fun_prop)))

theorem relabel_meas (l : Size d) :
    Measurable (fun z : Lift l × Fiber l => unpack z.1.1 z.2) := by
  have s := (scale_meas l).comp (show Measurable (fun z : Lift l × Fiber l => (z.1.1,z.2)) by fun_prop)
  exact ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_fst.comp s)).prodMk (measurable_snd.comp s)

theorem coordinates_meas (l : Size d) : Measurable (coordinates (l:=l)) :=
  (relabel_meas l).comp (bundle_mp zero_lt_one l).measurable

end PureHeat.Mechanics
