module

public import Heat.Readout

/-! Normalized local Gibbs weights and transport of moments under a bounded tilt. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs

open Stats Circuit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w f g : Ω → ℝ}

structure Weight (μ : Measure Ω) (w : Ω → ℝ) : Prop where
  meas : Measurable w
  pos : ∀ x, 0 < w x
  bound : ∀ᵐ x ∂μ, w x ≤ 1

theorem Weight.abs {w : Ω → ℝ} (h : Weight μ w) :
    ∀ᵐ x ∂μ, |w x| ≤ 1 := h.bound.mono fun x hx => (abs_of_pos (h.pos x)).trans_le hx

theorem Weight.dom (h : Weight μ w) (hf : Integrable f μ) :
    Integrable (fun x => w x * f x) μ := by
  refine hf.mono ((h.meas.aestronglyMeasurable).mul hf.aestronglyMeasurable) ?_
  filter_upwards [h.abs] with x hx
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

variable [IsProbabilityMeasure μ]

theorem Weight.int (h : Weight μ w) : Integrable w μ := by
  simpa using h.dom (integrable_const (1:ℝ))

theorem Weight.mass (h : Weight μ w) : 0 < avg μ w := by
  have hs : Function.support w = Set.univ := Set.eq_univ_of_forall fun x => (h.pos x).ne'
  rw [avg,integral_pos_iff_support_of_nonneg (fun x => (h.pos x).le) h.int,hs,measure_univ]
  exact zero_lt_one

theorem Weight.prob (h : Weight μ w) : IsProbabilityMeasure (tilt μ w) := by
  constructor
  rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.int.div_const _) (ae_of_all _ fun x =>
      div_nonneg (h.pos x).le h.mass.le),integral_div,show (∫ x, w x ∂μ) = avg μ w by rfl,
    div_self h.mass.ne',ENNReal.ofReal_one]

theorem Weight.expect (h : Weight μ w) (f : Ω → ℝ) :
    avg (tilt μ w) f = avg μ (fun x => w x*f x) / avg μ w := by
  rw [avg,tilt,integral_withDensity_eq_integral_toReal_smul
    (h.meas.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    show avg μ (fun x => w x*f x) = ∫ x, w x*f x ∂μ from rfl,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (h.pos x).le h.mass.le),smul_eq_mul]
  ring

theorem Weight.lp (h : Weight μ w) (hf : Measurable f) (hl : MemLp f 2 μ) :
    MemLp f 2 (tilt μ w) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  rw [tilt,integrable_withDensity_iff_integrable_smul'
    (h.meas.div_const _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((h.dom hl.integrable_sq).div_const (avg μ w)).congr ?_
  filter_upwards with x
  dsimp
  rw [ENNReal.toReal_ofReal (div_nonneg (h.pos x).le h.mass.le)]
  ring

end PureHeat.Gibbs
