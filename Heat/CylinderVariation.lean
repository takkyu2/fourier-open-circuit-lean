module

public import Heat.PatchVariation

/-! Total variation for every finite window, including the pinned coordinate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice Classical
variable {X : Type} {d : ℕ} {l : Size d} {r δ t ε : ℝ} {b : Moves X d} {ν : ProbabilityMeasure (Relative d)}
  {J : Finset (Sites d)}

def fill (J : Finset (Sites d)) (u : Patch J) : Sites d → ℝ :=
  fun i => if h : i ∈ J then u ⟨i,h⟩ else 0

theorem fill_cont (J : Finset (Sites d)) : Continuous (fill J) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ J
  · simp only [fill,dite_eq_left h]
    exact continuous_apply _
  simp only [fill,dite_eq_right h]
  exact continuous_const

theorem fill_eq (J : Finset (Sites d)) {x : Relative d} (p : x.1 0 = 0) :
    Set.EqOn (fill (J.erase 0) (trace (J.erase 0) x)) x.1 ↑J := by
  intro i hi
  rcases eq_or_ne i 0 with rfl|a
  · simp [fill,p]
  · simp [fill,trace,mem_erase.mpr ⟨a,hi⟩]

def LocalOn (J : Finset (Sites d)) (F : (Sites d → ℝ) → ℝ) :=
  ∀ x y, Set.EqOn x y ↑J → F x = F y

theorem variation (p : Tendsto periodLaw (volumes d) (𝓝 ν)) (J : Finset (Sites d)) (e : 0 < ε) :
    ∀ᶠ l in volumes d, ∀ F : (Sites d → ℝ) → ℝ, Measurable F → LocalOn J F →
      (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      |(∫ x, F x.1 ∂(periodLaw l : Measure (Relative d))) -
        ∫ x, F x.1 ∂(ν : Measure (Relative d))| ≤ ε := by
  filter_upwards [patch_tv p (notMem_erase (0 : Sites d) J) e] with l a F m u k
  have h (ρ : ProbabilityMeasure (Relative d)) (r : ∀ᵐ x ∂(ρ : Measure (Relative d)), x.1 0 = 0) :
      (∫ x, F x.1 ∂(ρ : Measure (Relative d))) =
      ∫ x, F (fill (J.erase 0) (trace (J.erase 0) x)) ∂(ρ : Measure (Relative d)) :=
    integral_congr_ae (r.mono fun x b => (u _ _ (fill_eq J b)).symm)
  rw [h (periodLaw l) ((period_zero l).mono fun _ v => abs_nonpos_iff.mp v),
    h ν ((no_walls p).mono fun _ v => v.1)]
  exact a (F ∘ fill _) (m.comp (fill_cont _).measurable) (fun _ => k _)

end PureHeat.PL
