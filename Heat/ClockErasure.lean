module

public import Heat.CircleTime
public import Heat.Resample

/-! A common clock turn, and a bounded encoding of arbitrary observables. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Classical Charges
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → ℝ} {q : Ω → ℝ} {G : ℝ × Ω → ℝ}

/-- Integrating over a full turn in the common angle removes every exceptional
choice of time. All section equalities may initially have different null sets. -/
theorem full_turn (m : Measurable F) (n : Measurable q) (l : Measurable G)
    (h : ∀ t : ℝ, ∀ᵐ x ∂μ, G (tickMod (q x - t),x) = F x) :
    ∀ᵐ x ∂μ, (∫ r, G (r,x) ∂uniformTime) = F x := by
  have p : ∀ᵐ z ∂uniformTime.prod μ, G (tickMod (q z.2 - -z.1),z.2) = F z.2 := by
    have a := l.comp ((mod_meas.comp ((n.comp measurable_snd).sub
      measurable_fst.neg)).prodMk measurable_snd)
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun a (m.comp measurable_snd))).mpr
      (ae_of_all _ fun t => h (-t))
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae p)]
    with x hx
  rw [← Circuit.expect_push (tick_mp (-q x)) (g:=fun t => G (t,x))
    (l.comp (measurable_id.prodMk measurable_const))]
  refine (integral_congr_ae (g:=fun _ => F x) ?_).trans (by simp)
  filter_upwards [hx] with t ht
  rw [show t - -q x = q x - -t by ring]
  exact ht

theorem arctan_lp (m : Measurable F) : MemLp (Real.arctan ∘ F) 2 μ := by
  refine bounded_lp (Real.continuous_arctan.measurable.comp m)
    (C:=Real.pi/2) (ae_of_all _ fun x => ?_)
  exact abs_le.mpr ⟨by simpa using (Real.neg_pi_div_two_lt_arctan (F x)).le,
    (Real.arctan_lt_pi_div_two _).le⟩

end PureHeat.Ergodic
