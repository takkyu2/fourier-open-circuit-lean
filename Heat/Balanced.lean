module

public import Heat.Ray

/-! Multipliers away from an edge preserve its gate identities. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable [Countable X] [Countable E]

structure Weight (T : ℝ) (F : Config X E → ℝ) : Prop where
  temp : 0 < T
  meas : Measurable F
  int : Integrable F (eqLaw X E T)

structure Balanced (T : ℝ) (w : Wiring X E) (F : Config X E → ℝ) : Prop
    extends Weight T F where
  bare : Bare T F
  fixed : ∀ e, F =ᵐ[eqLaw X E T] (F ∘ post w {e})

theorem Fixed.balanced {a : E → ℝ} (g : Fixed w a t T F)
    (m : Measurable F) (i : Integrable F (eqLaw X E T)) (hs : Clock.Spaced w a) (ht : 0 < T) :
    Balanced T w F := ⟨⟨ht,m,i⟩,g.bare m i hs ht,g.single m i hs ht⟩

theorem Weight.ray (m : Weight T F) (h : Ray H) :
    Integrable (fun x => F x * H (flat x)) (eqLaw X E T) :=
  m.int.mul_bdd (h.cont.measurable.comp flat_meas).aestronglyMeasurable (c:=1)
    ((ae_safe (fun _ => m.temp)).mono fun _ p => by rw [Real.norm_eq_abs];exact h.size p)

theorem Balanced.test (b : Balanced T w F) (h : Ray H) (c : Avoid (A w e) (B w e) H) :
    Test T w e (fun x => F x * H (flat x)) := by
  refine ⟨b.meas.mul (h.cont.measurable.comp flat_meas),b.toWeight.ray h,?_,?_⟩
  · intro a
    filter_upwards [b.bare.tape b.temp e a] with z p
    rw [p]
    cases a <;> rfl
  · filter_upwards [b.fixed e] with x v
    exact congrArg₂ (· * ·) v (c _ _ fun _ p q => (pulse_off w e x p q).symm)

end PureHeat.Ergodic
