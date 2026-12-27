module

public import Heat.StaticVolume
public import Heat.GasEnergy

/-! The equilibrium law in coordinates of the complete Darboux frame. -/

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

abbrev Fiber (l : Size d) := Circle l × Gas l × Drum l
abbrev fiberLaw (T : ℝ) (l : Size d) :=
  (stream (SitesOf l)).prod ((Charges.law T l).prod (switches l))

def separate (a : Lift l) (y : Labels l × Gas l) : Fiber l :=
  ((feed a y.1).1,y.2,(feed a y.1).2)

def bundle (y : Box l) : Lift l × Fiber l :=
  (y.1.1,separate y.1.1 (y.1.2,y.2))

theorem separate_mp (ht : 0 < T) (a : Lift l) :
    MeasurePreserving (separate a) ((Charges.labelLaw l).prod (Charges.law T l)) (fiberLaw T l) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  exact ((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp
    ((measurePreserving_prodAssoc (stream (SitesOf l)) (switches l) (Charges.law T l)).comp
      ((feed_mp a).prod (MeasurePreserving.id _)))

theorem separate_meas (l : Size d) : Measurable (Function.uncurry (separate (l:=l))) := by
  have p := (Charges.phi_meas l).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
      Measurable (fun x : Lift l × Labels l × Gas l => (x.1,x.2.1)))
  change Measurable (fun x : Lift l × Labels l × Gas l =>
    (Charges.phi (x.1,x.2.1),x.2.2,(splitLabels x.2.1).2))
  exact p.prodMk ((measurable_snd.comp measurable_snd).prodMk
    (measurable_snd.comp ((split_mp l).measurable.comp (measurable_fst.comp measurable_snd))))

theorem bundle_mp (ht : 0 < T) (l : Size d) :
    MeasurePreserving bundle (Charges.equilibrium T l) ((angles l).prod (fiberLaw T l)) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  exact ((MeasurePreserving.id (angles l)).skew_product (μc:=(Charges.labelLaw l).prod (Charges.law T l))
    (μd:=fiberLaw T l) (separate_meas l) (ae_of_all _ fun a => (separate_mp ht a).map_eq)).comp
    (measurePreserving_prodAssoc (angles l) (Charges.labelLaw l) (Charges.law T l))

def unpack (a : Circle l) (y : Fiber l) : Frame l :=
  ((a,y.1),y.2.1,deploy a y.2.2)

end PureHeat.Mechanics
