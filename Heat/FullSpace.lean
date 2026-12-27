module

public import Heat.Actual
public import Heat.CircleTime
public import Heat.Residue

/-! Full equilibrium including normalized static rectangles and all relative phases. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

/- `Charges.Mark` is defined in Heat.Specification.
One relative phase and two normalized static coordinates per positive edge. -/

instance (l : Size d) : IsProbabilityMeasure (labelLaw l) := by unfold labelLaw; infer_instance

instance (l : Size d) : IsProbabilityMeasure (base l) := by
  have := prob_angles l
  unfold base;infer_instance

theorem eq_prob (ht : 0 < T) (l : Size d) : IsProbabilityMeasure (equilibrium T l) := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  unfold equilibrium law eqLaw;infer_instance

def slide (t u : ℝ) (x : Box l) : Box l := (x.1,path t u x.1 x.2)

theorem path_mp (hd : dimensions d) (ht : 0 < T) (z : Env l) (t u : ℝ) :
    MeasurePreserving (path t u z) (law T l) (law T l) :=
  (z.1.2.spacing hd).mp ht t u

theorem path_meas (hd : dimensions d) (l : Size d) (t u : ℝ) :
    Measurable (Function.uncurry (path (l:=l) t u)) := by
  have k : Measurable (fun x : Box l => ((x.1.1,x.2) : Sample (geometry l))) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  let π : Box l → Sample (geometry l) := fun x => (x.1.1,x.2)
  have e : Function.uncurry (path (l:=l) t u) =
      (fun x : Sample (geometry l) => mesh (geometry l) x.1.1 t u x.2) ∘ π := by
    funext x
    unfold Function.uncurry path Function.comp π
    rfl
  rw [e]
  exact (mesh_env hd (geometry l) t u).comp (f:=π) k

theorem slide_mp (hd : dimensions d) (ht : 0 < T) (l : Size d) (t u : ℝ) :
    MeasurePreserving (slide t u) (equilibrium T l) (equilibrium T l) := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  exact (MeasurePreserving.id (base l)).skew_product (μc:=law T l) (μd:=law T l)
    (path_meas hd l t u) (ae_of_all _ fun z => (path_mp hd ht z t u).map_eq)

theorem advance_mp (hd : dimensions d) (ht : 0 < T) (l : Size d) (t : ℝ) :
    MeasurePreserving (advance t) (equilibrium T l) (equilibrium T l) := by
  have := prob_angles l
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have m : MeasurePreserving (rename t) (base l) (base l) :=
    (rotate_mp l t).prod (MeasurePreserving.id (labelLaw l))
  exact m.skew_product (μc:=law T l) (μd:=law T l)
    (path_meas hd l 0 t) (ae_of_all _ fun z => (path_mp hd ht z 0 t).map_eq)

theorem path_via (hd : dimensions d) (z : Env l) (x : Gas l) (r t u : ℝ) :
    path t u z (path r t z x) = path r u z x :=
  (z.1.2.spacing hd).via _ _ _ _

theorem path_self (hd : dimensions d) (z : Env l) (x : Gas l) (r : ℝ) :
    path r r z x = x := (z.1.2.spacing hd).route_self _ _

theorem path_safe (hd : dimensions d) (z : Env l) (r t : ℝ) {x : Gas l} (h : safe x) :
    safe (path r t z x) := (z.1.2.spacing hd).safe _ (r,x) h

theorem slide_via (hd : dimensions d) (r t u : ℝ) (x : Box l) :
    slide t u (slide r t x) = slide r u x := by
  simp only [slide,path_via hd]

theorem slide_self (hd : dimensions d) (r : ℝ) (x : Box l) : slide r r x = x := by
  simp only [slide,path_self hd]

theorem gas_safe (ht : 0 < T) (l : Size d) :
    ∀ᵐ x ∂law T l, safe x := ae_safe (fun _ => ht)

theorem box_safe (ht : 0 < T) (l : Size d) :
    ∀ᵐ x ∂equilibrium T l, safe x.2 :=
  Measure.quasiMeasurePreserving_snd.ae (gas_safe ht l)

theorem bulk_pos (l : Size d) : (0:ℝ) < Fintype.card (SitesOf l) := by
  exact_mod_cast Fintype.card_pos

end PureHeat.Charges
