module

public import Heat.AllCuts

/-! An arbitrary integrable period invariant survives each edge separately. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product Gibbs
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F G : Config X E → ℝ}

theorem Fixed.single (g : Fixed w a t T F) (m : Measurable F)
    (i : Integrable F (eqLaw X E T)) (hs : Spaced w a) (ht : 0 < T) (e : E) :
    F =ᵐ[eqLaw X E T] (F ∘ post w {e}) := by
  let r := a e-step
  have m' := hs.mp ht r t
  have p : r < a e := sub_lt_self _ step_pos
  have v : a e ≤ r + step := by unfold r;linarith
  have j : e ∈ active a r (a e) := ⟨0,by simpa using p,by simp⟩
  have k := (g.travel hs ht r).adjacent (m.comp m'.measurable)
    ((m'.integrable_comp m.aestronglyMeasurable).mpr i) hs ht p.le v j
  have q := g.same m i hs ht r
  filter_upwards [k,q,(post_mp ht (w.singleton e)).quasiMeasurePreserving.ae q] with x b c d
  exact c.symm.trans (b.trans d)

omit [Countable X] [Countable E] in
theorem Bare.tape (p : Bare T F) (ht : 0 < T) (e : E) (b : Bool) :
    ∀ᵐ z ∂(eqLaw X E T).prod coin, F (put b e z.1 z.2) = F z.1 := by
  obtain ⟨q,h⟩ := p
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    (put_mp ht b e).quasiMeasurePreserving.ae h] with z i j
  rw [put_first] at j
  exact j.trans i.symm

end PureHeat.Ergodic
