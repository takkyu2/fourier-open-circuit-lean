module

public import Heat.Stripe
public import Heat.PointMass

/-! Symmetric midpoint inequalities persist at the limit and exclude atoms at the two walls. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {D : Ω → ℝ} {t : ℝ}

def SymmetricPeak (F : ℝ → ℝ) : Prop :=
  (∀ s, F (-s) = F s) ∧ ∀ s t, F s * F t ≤ F ((s+t)/2)^2

theorem SymmetricPeak.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (e : ∀ i, SymmetricPeak (F i))
    (h : ∀ s, Tendsto (fun i => F i s) l (𝓝 (f s))) : SymmetricPeak f := by
  constructor
  · intro s
    exact tendsto_nhds_unique (h _) ((h s).congr' (Eventually.of_forall fun i => ((e i).1 s).symm))
  · intro s t
    exact le_of_tendsto_of_tendsto ((h s).mul (h t)) ((h _).pow 2)
      (Eventually.of_forall fun i => (e i).2 s t)

theorem SymmetricPeak.finite {X : Type*} [Fintype X] {w : (X → ℝ) → ℝ}
    (a : Law w) (b : Factor w) (D : (X → ℝ) →L[ℝ] ℝ) (n : ℕ) :
    SymmetricPeak (fun s => mean w (fun x => tent n (D x-s))) :=
  ⟨stripe_even b D _,stripe_mid a b D (Nat.cast_nonneg n)⟩

theorem SymmetricPeak.avoid (h : Measurable D)
    (e : ∀ n : ℕ, SymmetricPeak (fun s => ∫ x, tent n (D x - s) ∂μ))
    (ht : t ≠ 0) : ∀ᵐ x ∂μ, D x ≠ t := by
  have a := SymmetricPeak.of_tendsto e (tent_point h)
  exact no_atom h (no_peak h ht a.1 a.2)

end PureHeat.PL
