module

public import Heat.Places

/-! The time origin at the observed site is uniform. Integer choices at the old root cancel. -/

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

def mark (o : Place d) (r : ℝ) := o.clock.1 o.site - r
def dial (o : Place d) (r : ℝ) := Charges.rotate (mark o r) o.clock
def zone (o : Place d) (r : ℝ) := phase d (dial o r).1
def link (o : Place d) := project (siteMap o)

def stamp (x : Relative d) (r : ℝ) (e : Edge d) := phase d x.1 e + r

theorem stamp_eq (o : Place d) (r : ℝ) (e : Edge d) :
    stamp (field o) r e = phase d o.clock.1 (link o e) - mark o r := by
  simp only [stamp,phase,link,project,slot,field_at,mark]
  rw [sub_add_eq_add_sub,sub_sub_eq_add_sub,sub_add_eq_add_sub]
  rfl

theorem in_time (o : Place d) (r : ℝ) (e : Edge d) (t u : ℝ) :
    link o e ∈ active (zone o r) t u ↔
      ∃ m : ℤ, stamp (field o) r e + m ∈ Set.Ioc t u := by
  rw [zone,dial,Charges.active_rebase,stamp_eq]
  apply exists_congr
  intro n
  simp only [Set.mem_Ioc]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem dial_meas (l : Size d) (i : SitesOf l) :
    Measurable (β:=Lift l) (fun z : Lift l × ℝ => dial ⟨l,i,z.1⟩ z.2) := by
  unfold dial mark Charges.rotate
  exact Charges.reset_meas.comp (f:=fun z : Lift l × ℝ =>
    (z.1,Charges.tickMod (z.1.1 0 - (z.1.1 i - z.2)))) (measurable_fst.prodMk
      (Charges.mod_meas.comp ((((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
        measurable_fst))).sub (((measurable_pi_apply i).comp (measurable_subtype_coe.comp
        measurable_fst)).sub measurable_snd))))

theorem dial_mp (l : Size d) (i : SitesOf l) :
    MeasurePreserving (fun z : Lift l × ℝ => dial ⟨l,i,z.1⟩ z.2)
      ((angles l).prod uniformTime) (angles l) := by
  have := prob_angles l
  let f := fun (a : Lift l) (r : ℝ) => Charges.tickMod (r-(a.1 i - a.1 0))
  have m : MeasurePreserving (fun z : Lift l × ℝ => (z.1,f z.1 z.2))
      ((angles l).prod uniformTime) ((angles l).prod uniformTime) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) (by
      exact Charges.mod_meas.comp (measurable_snd.sub (((measurable_pi_apply i).comp
        (measurable_subtype_coe.comp measurable_fst)).sub ((measurable_pi_apply _).comp
        (measurable_subtype_coe.comp measurable_fst)))))
      (ae_of_all _ fun a => (Charges.tick_mp _).map_eq)
  convert (Charges.reset_mp l).comp m using 1
  ext z
  simp only [Function.comp_apply,Function.uncurry,dial,Charges.rotate,mark,f]
  rw [show z.1.1 0 - (z.1.1 i - z.2) = z.2 - (z.1.1 i - z.1.1 0) by ring]

end PureHeat.Spatial
