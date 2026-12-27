module

public import Heat.Volume

/-! Exponential momenta and uniform internal pairs on a fixed angular section. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

open ProbabilityTheory Set
open scoped ENNReal

theorem preserve_density {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → A}
    (hf : MeasurePreserving f μ μ) (w : A → ℝ≥0∞) (hw : Measurable w)
    (hinv : ∀ a, w (f a) = w a) :
    MeasurePreserving f (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨hf.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, ← hf.lintegral_comp (hw.indicator hs),
    ← lintegral_indicator (hf.measurable hs)]
  refine lintegral_congr fun x => ?_
  by_cases h : f x ∈ s <;> simp [h,hinv]

namespace Gate

instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin,unit,Real.volume_Ioo]

theorem prob {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (law T) :=
  isProbabilityMeasure_expMeasure (inv_pos.mpr hT)

theorem joint_prob {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (joint T) := by
  have := prob hT
  unfold joint; infer_instance

def boltz (T : ℝ) (p : Pair) : ℝ≥0∞ := exponentialPDF T⁻¹ p.1 * exponentialPDF T⁻¹ p.2
def square (q : Pair) : ℝ≥0∞ :=
  unit.indicator (1 : ℝ → ℝ≥0∞) q.1 * unit.indicator (1 : ℝ → ℝ≥0∞) q.2
def density (T : ℝ) (z : State) : ℝ≥0∞ := boltz T z.1 * square z.2

theorem pdf_meas (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

@[fun_prop] theorem boltz_meas (T : ℝ) : Measurable (boltz T) :=
  ((pdf_meas _).comp measurable_fst).mul ((pdf_meas _).comp measurable_snd)

theorem unit_meas : MeasurableSet unit := measurableSet_Ioo

@[fun_prop] theorem square_meas : Measurable square := by
  have h : Measurable (unit.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator unit_meas
  exact (h.comp measurable_fst).mul (h.comp measurable_snd)

theorem law_eq (T : ℝ) : law T = volume.withDensity (exponentialPDF T⁻¹) := rfl

theorem joint_eq (T : ℝ) : joint T = volume.withDensity (density T) := by
  have h : Measurable (unit.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator unit_meas
  rw [joint,law_eq,coin,← withDensity_indicator_one unit_meas,
    prod_withDensity (pdf_meas _) (pdf_meas _), prod_withDensity h h]
  exact prod_withDensity (boltz_meas _) square_meas

theorem boltz_total (T : ℝ) (hT : 0 < T) (p : Pair) (hx : 0 < p.1) (hy : 0 < p.2) :
    boltz T p = ENNReal.ofReal ((T⁻¹)^2 * Real.exp (-(T⁻¹*(p.1+p.2)))) := by
  rw [boltz, exponentialPDF_of_nonneg hx.le, exponentialPDF_of_nonneg hy.le]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_mul_mul_comm,← Real.exp_add,← pow_two, mul_add, neg_add]

theorem density_inv (T : ℝ) (hT : 0 < T) (z : State) : density T (scatter z) = density T z := by
  by_cases hr : regular z
  · obtain ⟨c,h⟩ := hr
    have a : patch c z.1 := h.1
    have b : patch c.rev (scatter z).1 := by rw [scatter_tile h]; exact a.rev
    have u : z.2.1 ∈ unit := a.row.inside a.2.1 h.2.1
    have v : z.2.2 ∈ unit := h.2.2
    have hu : (scatter z).2.1 ∈ unit := by rw [scatter_tile h]; exact (flip_tile h).2.2
    have hv : (scatter z).2.2 ∈ unit := by
      rw [scatter_tile h]; exact a.rev.row.inside a.rev.2.1 (flip_tile h).2.1
    rw [density,density,boltz_total T hT _ b.cells.1 b.cells.2.1,
      boltz_total T hT _ a.cells.1 a.cells.2.1,total]
    simp [square,u,v,hu,hv]
  · rw [scatter,dite_eq_right hr]
    simp only [density,square,flip, Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm (unit.indicator _ z.2.2)]

theorem gibbs_preserving {T : ℝ} (ht : 0 < T) : MeasurePreserving scatter (joint T) (joint T) := by
  rw [joint_eq]
  exact preserve_density volume_preserving (density T) (by unfold density; fun_prop) (density_inv T ht)

def equiv : State ≃ᵐ State :=
  ⟨⟨scatter,backward,undo,redo⟩,measurable_scatter,
    flip_preserving.measurable.comp (measurable_scatter.comp flip_preserving.measurable)⟩

theorem backward_gibbs {T : ℝ} (ht : 0 < T) :
    MeasurePreserving backward (joint T) (joint T) :=
  (gibbs_preserving ht).symm equiv

end Gate

end PureHeat
