module

public import Heat.AllSingles
public import Heat.BinRate

/-! Local conditional integrals against a global L¹ test. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product Gibbs
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F G : Config X E → ℝ}

variable {M : ℝ} {L : State → ℝ} {f g : Pair → ℝ}

/-- Integrate a gate score against a weight that does not see the resampled tape. -/
theorem average_gate (ht : 0 < T) (w : Wiring X E) (e : E) (b : Bool)
    (m : Measurable F) (i : Integrable F (eqLaw X E T))
    (h : ∀ᵐ z ∂(eqLaw X E T).prod coin, F (put b e z.1 z.2) = F z.1)
    (l : Measurable L) (k : ∀ x, clean x → |L x| ≤ M)
    (p : ∀ x, safe x → (∫ q, L (w.get (put b e x q) e) ∂coin) = f (w.get x e).1) :
    (∫ x, F x * L (w.get x e) ∂eqLaw X E T) =
      ∫ x, F x * f (w.get x e).1 ∂eqLaw X E T := by
  have := prob_eq X E ht
  have j := l.comp (w.measurable_get e)
  have a := i.mul_bdd j.aestronglyMeasurable (c:=M)
    ((ae_safe (fun _ => ht)).mono fun x hx => by
      rw [Real.norm_eq_abs];exact k _ (hx.edge w e))
  have r := put_mp (X:=X) ht b e
  have c := (r.integrable_comp (m.mul j).aestronglyMeasurable).mpr a
  rw [← expect_push r (g:=fun x => F x * L (w.get x e)) (m.mul j)]
  erw [integral_prod _ c]
  refine integral_congr_ae ?_
  filter_upwards [ae_safe (fun _ => ht),Measure.ae_ae_of_ae_prod h] with x hx hg
  rw [← p x hx,← integral_const_mul]
  exact integral_congr_ae (hg.mono fun q hq => congrArg (· * L (w.get (put b e x q) e)) hq)

end PureHeat.Ergodic
