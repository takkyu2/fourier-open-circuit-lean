module

public import Heat.IgnoreTape

/-! Fix the two tapes at the same deterministic value for almost all momenta. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F : Config X E → ℝ}

/-- A representative on the momentum space exists at this cut. -/
def Bare (T : ℝ) (F : Config X E → ℝ) : Prop :=
  ∃ q : Field E, ∀ᵐ x ∂eqLaw X E T, F x = F (x.1,q)

theorem Fixed.bare (g : Fixed w a t T F) (m : Measurable F) (i : Integrable F (eqLaw X E T))
    (hs : Spaced w a) (ht : 0 < T) : Bare T F := by
  have := prob_eq X E ht
  have h : ∀ᵐ z ∂((eqLaw X E T).prod (stream E)).prod (stream E),
      F z.1.1 = F (z.1.1.1,z.1.2,z.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (g.erase m i hs ht false),
      ((fill_mp ht false).prod (MeasurePreserving.id (stream E))).quasiMeasurePreserving.ae
        (g.erase m i hs ht true)] with z u v
    exact u.symm.trans v.symm
  have q := ((measurePreserving_prodAssoc (eqLaw X E T) (stream E)
    (stream E)).symm MeasurableEquiv.prodAssoc).comp Measure.measurePreserving_swap
  obtain ⟨r,p⟩ := (Measure.ae_ae_of_ae_prod (q.quasiMeasurePreserving.ae h)).exists
  exact ⟨r,p⟩

end PureHeat.Ergodic
