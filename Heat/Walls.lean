module

public import Heat.Gibbs

/-! A countable exceptional family independent of temperature. Its complement
is sufficient for every finite word, including negative times. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gate

open Set ProbabilityTheory

theorem meas_irr : MeasurableSet {x | Irrational x} :=
  (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.compl

theorem ae_irr {μ : Measure ℝ} [NullSingletonClass μ] : ∀ᵐ x ∂μ, Irrational x := by
  rw [ae_iff]
  simpa only [Irrational, not_not, Set.ofPred_mem_eq] using
    (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero μ

theorem ae_irr_add {μ ν : Measure ℝ} [SFinite ν] [NullSingletonClass ν] :
    ∀ᵐ p ∂μ.prod ν, Irrational (p.1+p.2) := by
  have h : MeasurableSet {p : Pair | Irrational (p.1+p.2)} :=
    (measurable_fst.add measurable_snd) meas_irr
  rw [Measure.ae_prod_iff_ae_ae h]
  refine ae_of_all μ fun x => ?_
  have hu := (Set.countable_range (fun q : ℚ => (q : ℝ) - x)).measure_zero ν
  rw [ae_iff]
  refine measure_mono_null ?_ hu
  intro y hy
  obtain ⟨q,hq⟩ := not_not.mp (show ¬ (x+y ∉ Set.range ((↑) : ℚ → ℝ)) from hy)
  exact ⟨q,by linarith⟩

instance instLawNull (T : ℝ) : NullSingletonClass (law T) := by
  rw [law_eq]
  exact ⟨fun x => withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

theorem ae_positive (T : ℝ) : ∀ᵐ x ∂law T, 0 < x := by
  rw [law_eq,ae_withDensity_iff (pdf_meas _)]
  filter_upwards [ae_irr] with x hx
  intro h
  exact lt_of_le_of_ne (le_of_not_gt fun hn => h (exponentialPDF_of_neg hn)) hx.ne_zero.symm

theorem ae_seed : ∀ᵐ u ∂coin, u ∈ unit ∧ Irrational u :=
  (ae_restrict_mem unit_meas).and ae_irr

theorem ae_fuel {T : ℝ} (hT : 0 < T) : ∀ᵐ p ∂(law T).prod (law T), fuel p := by
  have := prob hT
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_positive T),
    Measure.quasiMeasurePreserving_snd.ae (ae_positive T),
    Measure.quasiMeasurePreserving_fst.ae (ae_irr (μ := law T)),
    Measure.quasiMeasurePreserving_snd.ae (ae_irr (μ := law T)),ae_irr_add] with p x y a b c
  exact ⟨x,y,a,b,c⟩

theorem ae_clean {T : ℝ} (ht : 0 < T) : ∀ᵐ z ∂joint T, clean z := by
  have := prob ht
  have h : ∀ᵐ q ∂coin.prod coin, (q.1 ∈ unit ∧ Irrational q.1) ∧
      q.2 ∈ unit ∧ Irrational q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae ae_seed).and (Measure.quasiMeasurePreserving_snd.ae ae_seed)
  unfold joint
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_fuel ht),
    Measure.quasiMeasurePreserving_snd.ae h] with z a b
  exact ⟨a,b.1.1,b.2.1,b.1.2,b.2.2⟩

end PureHeat.Gate
