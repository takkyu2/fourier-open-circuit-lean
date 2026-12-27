module

public import Heat.DeleteOne
public import Heat.WholeBatch

/-! Every cut gives the same invariant after the clock is fixed. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product Gibbs
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F G : Config X E → ℝ}

theorem Fixed.adjacent (g : Fixed w a t T F) (m : Measurable F)
    (i : Integrable F (eqLaw X E T)) (hs : Spaced w a) (ht : 0 < T)
    (h : t ≤ u) (j : u ≤ t + step) (he : e ∈ active a t u) :
    F =ᵐ[eqLaw X E T] (F ∘ post w {e}) := by
  have mp := hs.mp ht u t
  have b := (g.travel hs ht u).bare (m.comp mp.measurable)
    ((mp.integrable_comp m.aestronglyMeasurable).mpr i) hs ht
  refine separate ht (hs.active_matching j) he (g.bare m i hs ht) b ?_
  refine ae_of_all _ fun x => ?_
  change F x = F (route w a u t (w.update (active a t u) scatter x))
  rw [← hs.run h j,hs.via,hs.route_self]

theorem Fixed.move (g : Fixed w a t T F) (m : Measurable F)
    (i : Integrable F (eqLaw X E T)) (hs : Spaced w a) (ht : 0 < T)
    (h : t ≤ u) (j : u ≤ t + step) :
    F =ᵐ[eqLaw X E T] (F ∘ route w a t u) := by
  rw [hs.run h j]
  exact whole_batch ht (hs.active_matching j) (fun _ e => g.adjacent m i hs ht h j e) m i

theorem Fixed.same (g : Fixed w a t T F) (m : Measurable F)
    (i : Integrable F (eqLaw X E T)) (hs : Spaced w a) (ht : 0 < T) (u : ℝ) :
    (F ∘ route w a u t) =ᵐ[eqLaw X E T] F := by
  have p {r s : ℝ} (h : r ≤ s) :
      (F ∘ route w a r t) =ᵐ[eqLaw X E T] (F ∘ route w a s t) := by
    refine byIntervals (fun r s => (F ∘ route w a r t) =ᵐ[eqLaw X E T] (F ∘ route w a s t))
      ?_ (fun _ _ _ _ _ p q => p.trans q) h
    intro r s a₁ a₂
    have mr := hs.mp ht r t
    have k := (g.travel hs ht r).move (m.comp mr.measurable)
      ((mr.integrable_comp m.aestronglyMeasurable).mpr i) hs ht a₁ a₂
    filter_upwards [(hs.mp ht s r).quasiMeasurePreserving.ae k] with x hx
    simp only [Function.comp_apply,hs.via,hs.route_self] at hx
    exact hx.symm
  have r : F ∘ route w a t t = F := funext fun x => by simp [hs.route_self]
  rcases le_total u t with h|h
  · simpa only [r] using p h
  · simpa only [r] using (p h).symm

end PureHeat.Ergodic
