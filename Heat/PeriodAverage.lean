module

public import Heat.Rephase

/-! A common clock period is equivalent to redrawing the origin angle. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {v w : Letter} {f g : ℝ → ℝ}

def orbit (s : ℝ) (Y : Family d) : Family d := fun l x => Y l (repaint s x)

theorem repaint_mp (ht : 0 < T) (l : Size d) (t : ℝ) :
    MeasurePreserving (repaint t) (equilibrium T l) (equilibrium T l) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  exact (rename_mp l (-t)).prod (MeasurePreserving.id _)

theorem repaint_meas (l : Size d) : Measurable (Function.uncurry (repaint (l:=l))) := by
  let a := fun z : ℝ × Box l => z.2.1.1
  have k : Measurable a := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have g : Measurable (fun z : ℝ × Box l => tickMod ((a z).1 0 - -z.1)) :=
    mod_meas.comp (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp k)).sub
      measurable_fst.neg)
  exact ((reset_meas.comp (k.prodMk g)).prodMk
    (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)

theorem repaint_joint (ht : 0 < T) (l : Size d) :
    MeasurePreserving (Function.uncurry (repaint (l:=l)))
      (uniformTime.prod (equilibrium T l)) (equilibrium T l) := by
  have := eq_prob ht l
  have k := (MeasurePreserving.id uniformTime).skew_product (repaint_meas l)
    (ae_of_all _ fun s => (repaint_mp ht l s).map_eq)
  exact measurePreserving_snd.comp k

theorem reset_average (m : Measurable F) (x : Box l) :
    projectClock F x =
      ∫ t, F ((reset x.1.1 t,x.1.2),x.2) ∂uniformTime := by
  have g : Measurable fun t => F ((reset x.1.1 t,x.1.2),x.2) :=
    m.comp (((reset_meas.comp (measurable_const.prodMk measurable_id)).prodMk
      measurable_const).prodMk measurable_const)
  rw [← expect_push (tick_mp (-x.1.1.1 0)) g]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change F ((reset x.1.1 (tickMod (x.1.1.1 0 - -t)),x.1.2),x.2) = _
  rw [show x.1.1.1 0 - -t = t - -x.1.1.1 0 by ring]

theorem avg_meas (m : Measurable F) : Measurable (projectClock F) :=
  ((m.comp (repaint_meas l)).stronglyMeasurable.integral_prod_left'
    (μ:=uniformTime)).measurable

instance cg (d : ℕ) : (volumes d).IsCountablyGenerated := by unfold volumes;infer_instance

end PureHeat.Charges
