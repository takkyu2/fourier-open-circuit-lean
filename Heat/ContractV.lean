module

public import Heat.Lattice

/-! Pointwise contraction with one internal coordinate resampled. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open Gate Wiring Clock Classical
variable {X E : Type*} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {r t u : ℝ}

/-- Resampling just the contracting coordinate of one internal square. -/
structure Close (e : E) (r : ℝ) (x y : Config X E) : Prop where
  first : safe x
  second : safe y
  p : x.1 = y.1
  fresh : x.2.1 = y.2.1
  other : ∀ f, f ≠ e → x.2.2 f = y.2.2 f
  gap : |x.2.2 e - y.2.2 e| ≤ r

theorem Close.mono (h : Close e r x y) {s : ℝ} (g : r ≤ s) : Close e s x y :=
  { h with gap := h.gap.trans g }

theorem Close.same (h : Close e r x y) (w : Wiring X E) {f : E} (k : f ≠ e) :
    w.get x f = w.get y f := by simp only [Wiring.get,h.p,h.fresh,h.other f k]

theorem Close.roll (h : Close e r x y) (w : Wiring X E) (f : E) :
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

theorem Close.step (h : Close e r x y) (hm : w.Matching S) :
    Close e (if e ∈ S then r/2 else r) (w.update S scatter x) (w.update S scatter y) := by
  refine ⟨h.first.forward hm,h.second.forward hm,?_,?_,?_,?_⟩
  · simp only [Wiring.update,fun f => (h.roll w f).1,h.p]
  · simp only [Wiring.update,fun f => (h.roll w f).2.1,h.fresh]
  · intro f hf
    simp only [Wiring.update,h.same w hf,h.other f hf]
  · by_cases p : e ∈ S
    · simp only [Wiring.update,ite_eq_left p]
      exact (h.roll w e).2.2.trans (by gcongr;exact h.gap)
    · simpa only [Wiring.update,ite_eq_right p] using h.gap

theorem turn_turn (x : Config X E) : turn (turn x) = x := rfl
theorem turn_safe (h : safe x) : safe (turn x) := ⟨h.1,h.2.2,h.2.1⟩

theorem turn_rev (w : Wiring X E) (S : Set E) (x : Config X E) :
    turn (w.update S backward x) = w.update S scatter (turn x) := rfl

end PureHeat.Charges
