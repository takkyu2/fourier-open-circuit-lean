module

public import Heat.CylinderVariation

/-! Uniform estimates for all local Borel tests dominated by one integrable function of independent coordinates. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice PL Stats
variable {d : ℕ} {ν : ProbabilityMeasure (Relative d)} {D : Finset (Sites d)}
  {Y : Type} [MeasurableSpace Y] {σ : Measure Y} [IsProbabilityMeasure σ]
  {f : (Sites d → ℝ) → Y → ℝ} {c : Y → ℝ} {ε : ℝ}

structure Limited (D : Finset (Sites d)) (c : Y → ℝ) (f : (Sites d → ℝ) → Y → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  localized : ∀ z, LocalOn D (fun x => f x z)
  bound : ∀ x z, f x z ∈ Set.Icc 0 (c z)

omit [IsProbabilityMeasure σ] in
theorem Limited.int (h : Limited D c f) (k : Integrable c σ) (x : Sites d → ℝ) :
    Integrable (f x) σ := by
  apply k.mono' (h.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact ae_of_all _ fun z => (Real.norm_of_nonneg (h.bound x z).1).trans_le (h.bound x z).2

theorem Limited.prod {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {g : A → Sites d → ℝ} (h : Limited D c f) (k : Integrable c σ) (m : Measurable g) :
    Integrable (fun z : A × Y => f (g z.1) z.2) (μ.prod σ) := by
  have p : MeasurePreserving Prod.snd (μ.prod σ) σ := measurePreserving_snd
  apply ((p.integrable_comp k.1).mpr k).mono'
    (h.meas.comp ((m.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  exact ae_of_all _ fun z =>
    (Real.norm_of_nonneg (h.bound _ _).1).trans_le (h.bound _ _).2

theorem Limited.mean_local (h : Limited D c f) (σ : Measure Y) :
    LocalOn D (fun x => ∫ z, f x z ∂σ) := by
  intro x y p
  exact integral_congr_ae (ae_of_all _ fun z => h.localized z x y p)

omit [IsProbabilityMeasure σ] in
theorem Limited.mean_range (h : Limited D c f) (k : Integrable c σ) (x : Sites d → ℝ) :
    (∫ z, f x z ∂σ) ∈ Set.Icc (0:ℝ) (∫ z, c z ∂σ) :=
  ⟨integral_nonneg (fun z => (h.bound x z).1),
    integral_mono (h.int k x) k (fun z => (h.bound x z).2)⟩

end PureHeat.Bulk
