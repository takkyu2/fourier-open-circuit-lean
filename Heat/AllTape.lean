module

public import Heat.OneTape

/-! Uniform stable fibers over an arbitrary countable wiring. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable {r : E → ℝ}

/-- Simultaneous control of the entire stable tape. -/
structure Aligned (r : E → ℝ) (x y : Config X E) : Prop where
  first : safe x
  second : safe y
  p : x.1 = y.1
  fresh : x.2.1 = y.2.1
  gap : ∀ e, |x.2.2 e - y.2.2 e| ≤ r e

theorem Aligned.roll (h : Aligned r x y) (w : Wiring X E) (f : E) :
    (scatter (w.get x f)).1 = (scatter (w.get y f)).1 ∧
    (scatter (w.get x f)).2.1 = (scatter (w.get y f)).2.1 ∧
    |(scatter (w.get x f)).2.2 - (scatter (w.get y f)).2.2| ≤
      |x.2.2 f-y.2.2 f|/2 := by
  obtain ⟨c,hc⟩ := (h.first.edge w f).regular
  have q : w.get y f ∈ tile c := by
    refine ⟨?_,?_,(h.second.edge w f).2.2.1⟩
    · simpa only [Wiring.get,h.p,Set.mem_ofPred_eq] using (show patch c (w.get x f).1 from hc.1)
    · simpa only [Wiring.get,h.fresh] using
        (show (w.get x f).2.1 ∈ segment c.r c.N c.j c.k from hc.2.1)
  rw [scatter_tile hc,scatter_tile q]
  simp only [Code.act,Code.tape,Wiring.get,h.p,h.fresh,true_and,add_sub_add_left_eq_sub,← mul_sub,
    abs_mul,abs_of_pos (patch.width q.1).1]
  linarith [mul_le_mul_of_nonneg_right (patch.width q.1).2.le (abs_nonneg (x.2.2 f-y.2.2 f))]

theorem Aligned.step (h : Aligned r x y) (hm : w.Matching S) :
    Aligned (fun e => if e ∈ S then r e/2 else r e) (w.update S scatter x) (w.update S scatter y) := by
  refine ⟨h.first.forward hm,h.second.forward hm,?_,?_,?_⟩
  · simp only [Wiring.update,fun f => (h.roll w f).1,h.p]
  · simp only [Wiring.update,fun f => (h.roll w f).2.1,h.fresh]
  · intro e
    by_cases p : e ∈ S
    · simp only [Wiring.update,ite_eq_left p]
      exact (h.roll w e).2.2.trans (by gcongr;exact h.gap e)
    · simpa only [Wiring.update,ite_eq_right p] using h.gap e

end PureHeat.Ergodic
