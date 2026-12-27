module

public import Heat.Tilt

/-! Normalize a positive integrable Gibbs weight without assuming it is bounded. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : Ω → ℝ}
open Gibbs Stats

theorem normalization (h : Integrable w μ) (p : ∀ x, 0 < w x) : 0 < avg μ w := by
  have hs : Function.support w = Set.univ := Set.eq_univ_of_forall fun x => (p x).ne'
  rw [avg,integral_pos_iff_support_of_nonneg (fun x => (p x).le) h,hs,measure_univ]
  exact zero_lt_one

theorem tilt_prob (h : Integrable w μ) (p : ∀ x, 0 < w x) : IsProbabilityMeasure (tilt μ w) := by
  have n := normalization h p
  constructor
  rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.div_const _) (ae_of_all _ fun x =>
      div_nonneg (p x).le n.le),integral_div,show (∫ x, w x ∂μ) = avg μ w by rfl,
    div_self n.ne',ENNReal.ofReal_one]

theorem expectation (m : Measurable w) (h : Integrable w μ) (p : ∀ x, 0 < w x)
    (f : Ω → ℝ) : avg (tilt μ w) f = avg μ (fun x => w x*f x) / avg μ w := by
  have n := normalization h p
  rw [avg,tilt,integral_withDensity_eq_integral_toReal_smul
    (m.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    show avg μ (fun x => w x*f x) = ∫ x, w x*f x ∂μ from rfl,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (p x).le n.le),smul_eq_mul]
  ring

end PureHeat.Bulk
