module

public import Heat.WindowMajorant

/-! A version of the local variation bound with an integrable independent majorant. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice PL Stats
variable {d : ℕ} {ν : ProbabilityMeasure (Relative d)} {D : Finset (Sites d)}
  {Y : Type} [MeasurableSpace Y] {σ : Measure Y} [IsProbabilityMeasure σ]
  {f : (Sites d → ℝ) → Y → ℝ} {c : Y → ℝ} {ε : ℝ}

def onBox (l : Size d) (f : (Sites d → ℝ) → Y → ℝ)
    (a : Heights (geometry l) × Y) := f (environment l a.1).1 a.2
def onLimit (f : (Sites d → ℝ) → Y → ℝ)
    (x : Relative d × Y) := f x.1.1 x.2

theorem joint_variation (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (D : Finset (Sites d)) (k : Integrable c σ) (u : ∀ z, 0 ≤ c z) (e : 0 < ε) :
    ∀ᶠ l in volumes d, ∀ f, Limited D c f →
    |(∫ x, onBox l f x ∂(angles l).prod σ) -
      ∫ x, onLimit f x ∂(ν : Measure (Relative d)).prod σ| ≤ ε := by
  let M := (∫ z, c z ∂σ) + 1
  have t : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg u) one_pos
  filter_upwards [variation p D (show 0 < ε/M by positivity)] with l a f h
  have m : Measurable (fun x => ∫ z, f x z ∂σ) :=
    (h.meas.stronglyMeasurable.integral_prod_right' (ν:=σ)).measurable
  have b (x) : (∫ z, f x z ∂σ) / M ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (h.mean_range k x).1 t.le,
      (div_le_one t).mpr ((h.mean_range k x).2.trans (le_add_of_nonneg_right zero_le_one))⟩
  have g := a _ (m.div_const M) (fun x y q => congrArg (· / M) (h.mean_local σ x y q)) b
  simp only [integral_div,← sub_div,abs_div,abs_of_pos t] at g
  have t' : Measurable (fun a : Relative d => ∫ z, f a.1 z ∂σ) := m.comp measurable_subtype_coe
  rw [← (period_mp l).map_eq,integral_map (period_mp l).measurable.aemeasurable
    t'.aestronglyMeasurable] at g
  have w : Integrable (onBox l f) ((angles l).prod σ) :=
    h.prod k (measurable_subtype_coe.comp (period_mp l).measurable)
  have v : Integrable (onLimit f) ((ν : Measure (Relative d)).prod σ) :=
    h.prod k measurable_subtype_coe
  rw [integral_prod _ w,integral_prod _ v]
  exact (div_le_div_iff_of_pos_right t).mp g

end PureHeat.Bulk
