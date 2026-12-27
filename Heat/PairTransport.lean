module

public import Heat.GateIntegration

/-! A gate invariant pairs equally with the two conditional means of a score. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product Gibbs
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F G : Config X E → ℝ}

variable {M : ℝ} {L : State → ℝ} {f g : Pair → ℝ}

structure Test (T : ℝ) (w : Wiring X E) (e : E) (F : Config X E → ℝ) : Prop where
  meas : Measurable F
  int : Integrable F (eqLaw X E T)
  tape : ∀ b, ∀ᵐ z ∂(eqLaw X E T).prod coin, F (put b e z.1 z.2) = F z.1
  gate : F =ᵐ[eqLaw X E T] (F ∘ post w {e})

theorem Test.transport (c : Test T w e F) (ht : 0 < T) (k : Link f g M L) :
    (∫ x, F x * f (w.get x e).1 ∂eqLaw X E T) =
      ∫ x, F x * g (w.get x e).1 ∂eqLaw X E T := by
  have p := average_gate (f:=f) ht w e false c.meas c.int (c.tape _) k.meas k.small
    (by
      intro x hx
      have h := (k.sides _ (hx.edge w e).1 _ (hx.2.2 e)).1
      simpa [Wiring.get,put] using h)
  have l := k.meas.comp (backward_gibbs ht).measurable
  have q := average_gate (f:=g) ht w e true c.meas c.int (c.tape _) l
    (fun _ h => k.small _ h.backward_clean) (by
      intro x hx
      have h := (k.sides _ (hx.edge w e).1 _ (hx.2.1 e)).2
      simpa [Wiring.get,put] using h)
  rw [← p,← q,← expect_push (post_mp ht (w.singleton e))
    (g:=fun x => F x * (L ∘ backward) (w.get x e)) (c.meas.mul (l.comp (w.measurable_get e)))]
  refine integral_congr_ae ?_
  filter_upwards [c.gate] with x a
  exact congrArg₂ (· * ·) a (by
    dsimp [Function.comp,post]
    rw [(w.singleton e).get_update x scatter (Set.mem_singleton e),undo])

end PureHeat.Ergodic
