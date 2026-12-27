module

public import Heat.AllReturns

/-! Independent replacement of either entire internal tape. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

def fill (b : Bool) (x : Config X E) (q : E → ℝ) : Config X E :=
  if b then (x.1,x.2.1,q) else (x.1,q,x.2.2)

theorem fill_mp (ht : 0 < T) (b : Bool) :
    MeasurePreserving (fun z : Config X E × (E → ℝ) => fill b z.1 z.2)
      ((eqLaw X E T).prod (stream E)) (eqLaw X E T) := by
  have := prob_momenta (X:=X) (T:=fun _ => T) (fun _ => ht)
  let m := momenta (fun _ : X => T)
  have k := measurePreserving_prodAssoc m ((stream E).prod (stream E)) (stream E)
  have u := (measurePreserving_prodAssoc (stream E) (stream E) (stream E))
  have v := measurePreserving_snd (μ:=stream E) (ν:=stream E)
  cases b
  · exact ((MeasurePreserving.id m).prod
      ((v.prod (MeasurePreserving.id (stream E))).comp
        (((measurePreserving_prodAssoc (stream E) (stream E) (stream E)).symm MeasurableEquiv.prodAssoc).comp
          (((MeasurePreserving.id (stream E)).prod Measure.measurePreserving_swap).comp u)))).comp k
  · exact ((MeasurePreserving.id m).prod (((MeasurePreserving.id (stream E)).prod v).comp u)).comp k


theorem fill_aligned (b : Bool) (g : safe x) {q : E → ℝ} (u : ∀ e, ready (q e)) :
    Aligned (fun _ => 1) (face b x) (face b (fill b x q)) := by
  have a := face_safe b g
  have c : safe (face b (fill b x q)) := by
    cases b
    · exact ⟨g.1,g.2.2,u⟩
    · exact ⟨g.1,g.2.1,u⟩
  refine ⟨a,c,by cases b <;> rfl,by cases b <;> rfl,fun e => ?_⟩
  obtain ⟨i,j⟩ := (a.2.2 e).1
  obtain ⟨k,l⟩ := (c.2.2 e).1
  rw [abs_le];constructor <;> linarith

end PureHeat.Ergodic
