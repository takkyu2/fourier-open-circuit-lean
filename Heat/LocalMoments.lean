module

public import Heat.FluctuationCost
public import Heat.ViewVariation
public import Heat.ViewLaw

/-! Every bounded Borel test has the correct second moment, uniformly in the site. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {X Y : Box l → ℝ} {F G : Reading J → ℝ}
open PureHeat.PL
variable {ν : ProbabilityMeasure (Relative d)} {𝒜 : Set (Family d)}

theorem all_view (ht : 0 < T) (J : Finset (Sites d))
    (p : Tendsto periodLaw (volumes d) (𝓝 ν)) (e : 0 < ε) :
    ∀ᶠ l in volumes d, ∀ i : SitesOf l, ∀ F : Reading J → ℝ, Measurable F →
      (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      |(∫ x, F (view J i x) ∂equilibrium T l) - ∫ x, F x ∂localMeasure T J ν| ≤ ε := by
  filter_upwards [fits_large J,view_limit ht J p e] with l a b i F m k
  rw [expect_push (view_mp ht a i) m]
  exact b F m k

theorem bounded_square_limit (ht : 0 < T) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (m : Measurable F) (k : ∀ z, |F z| ≤ B) :
    Tendsto (fun l => ms (equilibrium T l) (fun x => F (view J 0 x)))
      (volumes d) (𝓝 (ms (localMeasure T J ν) F)) := by
  let C := B^2+1
  have a : 0 < C := by unfold C; positivity
  let g := fun z => F z^2/C
  have w : Measurable g := (m.pow_const 2).div_const _
  have v (z) : g z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sq_nonneg _) a.le,(div_le_iff₀ a).mpr (by
      have q := pow_le_pow_left₀ (abs_nonneg (F z)) (k z) 2
      rw [sq_abs] at q
      unfold C
      linarith)⟩
  apply Metric.tendsto_nhds.mpr
  intro ε h
  filter_upwards [all_view ht J p (show 0 < (ε/2)/C by positivity)] with l b
  have s := b 0 g w v
  simp only [g,integral_div,← sub_div,abs_div,abs_of_pos a] at s
  rw [Real.dist_eq]
  exact ((div_le_div_iff_of_pos_right a).mp s).trans_lt (half_lt_self h)

theorem bounded_local (ht : 0 < T) (m : Measurable F) (k : ∀ z, |F z| ≤ B) (l : Size d) :
    LocalL2 T l J F := by
  have := eq_prob ht l
  intro i
  have a : Measurable (sampledAt J F l i) := m.comp (meas_view J i)
  exact ⟨a,bounded_lp a (ae_of_all _ fun x => k _)⟩

end PureHeat.Charges
