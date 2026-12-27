module

public import Heat.JointVariation

/-! Bounds which hold almost surely on a fixed finite window persist under the limiting Gibbs measure. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice PL Stats
variable {d : ℕ} {ν : ProbabilityMeasure (Relative d)} {D : Finset (Sites d)}
  {Y : Type} [MeasurableSpace Y] {σ : Measure Y} [IsProbabilityMeasure σ]
  {f : (Sites d → ℝ) → Y → ℝ} {c : Y → ℝ} {ε : ℝ}

theorem pass_bound (p : Tendsto periodLaw (volumes d) (𝓝 ν)) (k : Measurable c)
    (m : Measurable (Function.uncurry f)) (s : ∀ z, LocalOn D (fun x => f x z))
    (q : ∀ᶠ l in volumes d, ∀ᵐ z ∂(angles l).prod σ, onBox l f z ≤ c z.2) :
    ∀ᵐ z ∂(ν : Measure (Relative d)).prod σ, onLimit f z ≤ c z.2 := by
  let χ (x : Sites d → ℝ) (z : Y) := if f x z ≤ c z then (0:ℝ) else 1
  have h : Limited D (fun _ => 1) χ :=
    ⟨Measurable.ite (measurableSet_le m (k.comp measurable_snd)) measurable_const measurable_const,
      fun z x y t => by simp only [χ,s z x y t],
      fun x z => by unfold χ;split <;> simp⟩
  let μ := (ν : Measure (Relative d)).prod σ
  have g : Integrable (onLimit χ) μ := h.prod (integrable_const 1) measurable_subtype_coe
  have b : 0 ≤ ∫ z, onLimit χ z ∂μ := integral_nonneg fun z => (h.bound _ _).1
  have e : (∫ z, onLimit χ z ∂μ) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add ?_) b
    intro δ u
    obtain ⟨l,v,a⟩ := (q.and (joint_variation p D
      (integrable_const (μ:=σ) (1:ℝ)) (fun _ => zero_le_one) u)).exists
    have r : (∫ z, onBox l χ z ∂(angles l).prod σ) = 0 :=
      integral_eq_zero_of_ae (v.mono fun z y => ite_eq_left y)
    have t := a χ h
    rw [r,zero_sub,abs_neg,abs_of_nonneg b] at t
    rwa [zero_add]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => (h.bound _ _).1) g).mp e] with z a
  exact of_not_not fun r => one_ne_zero ((ite_eq_right r).symm.trans a)

end PureHeat.Bulk
