module

public import Heat.JointResponse
public import Heat.Entries

/-! Recover the ordered angular integral directly from the stationary product of the physical variables. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

open Process

def collect (w : ℝ × Box l) := (w.2.1.1,w.1,w.2.2)

theorem collect_mp (ht : 0 < T) (l : Size d) :
    MeasurePreserving collect (angle.prod (equilibrium T l))
      ((angles l).prod (Lattice.base (SitesOf l) d T)) := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have := eq_prob ht l
  have := prob_angles l
  have m : MeasurePreserving Prod.fst (lawX (SitesOf l) d T) (law T l) :=
    measurePreserving_fst
  have r : MeasurePreserving (Prod.map id Prod.fst) (actualLaw T l)
      ((angles l).prod (law T l)) := (MeasurePreserving.id _).prod m
  exact (Product.rotate angle (angles l) (law T l)).comp
    ((MeasurePreserving.id _).prod (r.comp (state_mp l ht)))

def angleRead (l : Size d) (h : Fin d → ℝ) (t : ℝ) (a : Lift l) :=
  stationary (geometry l) a.1 h t

theorem angle_meas (hd : dimensions d) (l : Size d) (h : Fin d → ℝ) (t : ℝ) :
    Measurable (Function.uncurry (angleRead l h t)) :=
  (path_env hd (geometry l) h).comp
    (f:=fun x : Lift l × sample (SitesOf l) d => (x.2.1+t,x.1,x.2.2)) (by fun_prop)

theorem angle_L2 (hd : dimensions d) (ht : 0 < T) (l : Size d) (h : Fin d → ℝ) (t : ℝ) :
    MemLp (Function.uncurry (angleRead l h t)) 2
      ((angles l).prod (Lattice.base (SitesOf l) d T)) := by
  have := eq_prob ht l
  have r := collect_mp ht l
  obtain ⟨_,p⟩ := current_power hd ht l h
  rw [← r.map_eq,memLp_map_measure_iff (angle_meas hd l h t).aestronglyMeasurable
    r.measurable.aemeasurable]
  exact p.shifted.lp t

theorem joint_entry (hd : dimensions d) (ht : 0 < T) (l : Size d) (k h : Fin d → ℝ) (t : ℝ) :
    cov (equilibrium T l) (current l k 0) (current l h t) / density (SitesOf l) T =
    Reply.entry l T k h t := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  rw [← time_average hd ht]
  have p := cov_push (collect_mp ht l) (angle_meas hd l k 0) (angle_meas hd l h t)
  rw [cov_disintegrate (angle_L2 hd ht l k 0) (angle_L2 hd ht l h t)] at p
  unfold Reply.entry Reply.mixed
  rw [integral_div]
  exact congrArg (· / density (SitesOf l) T) p

end PureHeat.Charges
