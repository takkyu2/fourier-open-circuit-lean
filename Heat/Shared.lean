module

public import Heat.Anchor

/-! Comparison in a common restricted domain with a controlled boundary cost. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real
variable {X : Type*} [Fintype X] {w v f : (X → ℝ) → ℝ} {B C s : ℝ}

omit [Fintype X] in
theorem Law.minimum (h : Law w) (g : Law v) : Law (fun x => min (w x) (v x)) := by
  refine ⟨⟨h.cont.min g.cont,fun x => le_min (h.nn x) (g.nn x),?_,?_⟩,lt_min h.base g.base⟩
  · refine HasCompactSupport.intro h.compact.isCompact fun x hx => ?_
    have p : w x = 0 := by
      by_contra e
      exact hx (subset_tsupport w (show x ∈ Function.support w from e))
    rw [p,min_eq_left (g.nn x)]
  · have e : {x | 0 < min (w x) (v x)} = {x | 0 < w x} ∩ {x | 0 < v x} := by
      ext; simp
    rw [e];exact h.shape.inter g.shape

theorem Law.shared (h : Law w) (g : Law v) (c : 0 ≤ B)
    (e : ∀ x, w x ≤ v x * exp B) : Trim w (fun x => min (w x) (v x)) B := by
  refine ⟨fun _ => min_le_left ..,?_⟩
  rw [Z,Z,← integral_mul_const]
  refine integral_mono (den_int h.toDensity)
    ((den_int (h.minimum g).toDensity).mul_const _) fun x => ?_
  rw [min_mul_of_nonneg _ _ (exp_pos B).le]
  exact le_min (le_mul_of_one_le_right (h.nn x) (one_le_exp_iff.mpr c)) (e x)

theorem Law.dist {g : (X → ℝ) → ℝ} (h : Law w) (a : Continuous f) (b : Continuous g)
    (e : ∀ x, |f x-g x| ≤ C) : |mean w f-mean w g| ≤ C := by
  rw [mean,mean,← sub_div,abs_div,abs_of_pos h.pos,div_le_iff₀ h.pos,Z,mul_comm C,
    ← integral_mul_const,← integral_sub (den_mul h.toDensity a) (den_mul h.toDensity b)]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((den_int h.toDensity).mul_const _) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (h.nn _)]
  exact mul_le_mul_of_nonneg_left (e x) (h.nn x)

theorem compare_means {w' v' g : (X → ℝ) → ℝ} {D A : ℝ}
    (h : Law w) (l : Law w') (j : Law v) (r : Law v') (t : Trim w w' B) (u : Trim v v' B)
    (c : 0 ≤ D) (e : ∀ x, w' x ≤ v' x * exp D) (e' : ∀ x, v' x ≤ w' x * exp D)
    (cf : Continuous f) (cg : Continuous g) (hf : curvature w f C) (hg : curvature v g C)
    (a : ∀ x, |f x - g x| ≤ A) (hs : 0 ≤ s) :
    s*|mean w f-mean v g| ≤ 2*(B+D+C*s^2)+s*A := by
  have m := l.minimum r
  have p := (t.trans (l.shared r c e)).compare h m cf hf s
  have q : Trim v' (fun x => min (w' x) (v' x)) D := by
    simpa only [min_comm] using r.shared l c e'
  have y := (u.trans q).compare j m cg hg s
  let z := fun x => min (w' x) (v' x)
  have k := m.dist cf cg a
  rw [abs_sub_comm] at p
  have b := abs_sub_le (mean w f) (mean z f) (mean v g)
  have d := abs_sub_le (mean z f) (mean z g) (mean v g)
  have w₀ := mul_le_mul_of_nonneg_left (b.trans
    (add_le_add (le_refl _) (d.trans (add_le_add k (le_refl _))))) hs
  unfold z at w₀
  linarith

end PureHeat.PL
