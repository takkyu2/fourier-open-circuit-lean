module

public import Heat.CompactLaw

/-! Scheffé's lemma for equal finite masses along a countably generated filter. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

theorem L1_from_mass {Y A : Type} [MeasurableSpace Y] {ρ : Measure Y}
    {l : Filter A} [l.IsCountablyGenerated]
    {q : A → Y → ℝ} {p : Y → ℝ}
    (h : Integrable p ρ) (a : ∀ y, 0 ≤ p y)
    (k : ∀ i, Integrable (q i) ρ) (b : ∀ i y, 0 ≤ q i y)
    (e : ∀ i, (∫ y, q i y ∂ρ) = ∫ y, p y ∂ρ)
    (u : ∀ y, Tendsto (fun i => q i y) l (𝓝 (p y))) :
    Tendsto (fun i => ∫ y, |q i y-p y| ∂ρ) l (𝓝 0) := by
  let w i y := min (q i y) (p y)
  have g (i y) : ‖w i y‖ ≤ p y :=
    (Real.norm_of_nonneg (le_min (b i y) (a y))).trans_le (min_le_right ..)
  have t (i) : Integrable (w i) ρ := (k i).inf h
  have z : Tendsto (fun i => ∫ y, w i y ∂ρ) l (𝓝 (∫ y, p y ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence p
      (Eventually.of_forall fun i => (t i).1) (Eventually.of_forall fun i => ae_of_all _ (g i))
      h (ae_of_all _ fun y => ?_)
    simpa only [min_self] using (u y).min (tendsto_const_nhds (x:=p y))
  have d (i) : (∫ y, |q i y-p y| ∂ρ) = 2*((∫ y, p y ∂ρ)-∫ y, w i y ∂ρ) := by
    have r : (fun y => |q i y-p y|) = fun y => q i y+p y-2*w i y := by
      funext y
      unfold w
      rcases le_total (q i y) (p y) with c|c
      · rw [min_eq_left c,abs_of_nonpos (sub_nonpos.mpr c)]; ring
      · rw [min_eq_right c,abs_of_nonneg (sub_nonneg.mpr c)]; ring
    rw [r,integral_sub (show Integrable (fun y => q i y+p y) ρ from (k i).add h) ((t i).const_mul _),integral_add (k i) h,e,integral_const_mul]
    ring
  simp_rw [d]
  simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x:=∫ y, p y ∂ρ)).sub z).const_mul 2

end PureHeat.PL
