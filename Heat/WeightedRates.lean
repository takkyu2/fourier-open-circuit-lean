module

public import Heat.PairTransport

/-! Gate identities pass to the rate equation by dominated convergence at fixed temperature. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product Gibbs
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F G : Config X E → ℝ}

variable {M : ℝ} {L : State → ℝ} {f g : Pair → ℝ}

theorem Test.pair_id (c : Test T w e F) (ht : 0 < T) (k : Access f g) :
    (∫ x, F x * f (w.get x e).1 ∂eqLaw X E T) =
      ∫ x, F x * g (w.get x e).1 ∂eqLaw X E T := by
  obtain ⟨A,B,u,v,z⟩ := k
  have p (n : ℕ) : (∫ x, F x * A n (w.get x e).1 ∂eqLaw X E T) =
      ∫ x, F x * g (w.get x e).1 ∂eqLaw X E T := by
    obtain ⟨_,_,h⟩ := v n
    exact c.transport ht h
  have q : Tendsto (fun n => ∫ x, F x * A n (w.get x e).1 ∂eqLaw X E T)
      atTop (𝓝 (∫ x, F x * f (w.get x e).1 ∂eqLaw X E T)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖ * B)
      ?_ (c.int.norm.mul_const B) ?_ ?_
    · intro n
      obtain ⟨_,_,h⟩ := v n
      obtain ⟨a,m,j⟩ := h.meas_left
      refine (c.meas.mul (m.comp (measurable_fst.comp
        (w.measurable_get e)))).aestronglyMeasurable.congr ?_
      filter_upwards [ae_safe (fun _ => ht)] with x hx
      exact congrArg (F x * ·) (j _ (hx.edge w e).1)
    · intro n
      filter_upwards [ae_safe (fun _ => ht)] with x hx
      rw [norm_mul,Real.norm_eq_abs (A n _)]
      exact mul_le_mul_of_nonneg_left (u n _ (hx.edge w e).1) (norm_nonneg _)
    · filter_upwards [ae_safe (fun _ => ht)] with x hx
      exact tendsto_const_nhds.mul (z _ (hx.edge w e).1)
  simp_rw [p] at q
  exact tendsto_nhds_unique q tendsto_const_nhds

theorem Test.skew_zero (c : Test T w e F) (ht : 0 < T) {s t : ℝ} (u : 0 ≤ s) (v : 0 ≤ t) :
    (∫ x, F x * skew s t (w.get x e).1 ∂eqLaw X E T) = 0 := by
  simpa using c.pair_id ht (skew_access u v)

end PureHeat.Ergodic
