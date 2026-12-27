module

public import Heat.HarmonicMean

/-! Uniform bounds and measurability of the cross terms before passage to the limit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

open Process
variable {X : Type*} [Fintype X] [Nonempty X] {b : Moves X d}

omit [NeZero d] [Nonempty X] in
theorem mixed_meas (hd : dimensions d) (ht : 0 < T) (b : Moves X d) (x h : Fin d → ℝ) :
    Measurable fun p : ℝ × Heights b => mixed T b p.2.1 x h p.1 := by
  have := prob_eq X (Links X d) ht
  let F := fun (x : Fin d → ℝ) (t : ℝ × Heights b → ℝ) (p : (ℝ × Heights b) × sample X d) =>
    stationary b p.1.2.1 x (t p.1) p.2
  have m (x) {t : ℝ × Heights b → ℝ} (hm : Measurable t) : Measurable (F x t) :=
    (path_env hd b x).comp
      (f := fun p : (ℝ × Heights b) × sample X d => (p.2.1 + t p.1,p.1.2,p.2.2)) (by fun_prop)
  have r := (m x (t := fun _ => 0) measurable_const).mul (m h measurable_fst)
  exact (r.stronglyMeasurable.integral_prod_right' (ν := base X d T)).measurable.div_const _

omit [NeZero d] in
theorem mixed_bound (hd : dimensions d) (ht : 0 < T) {a : X → ℝ}
    (ha : short b a) (x h : Fin d → ℝ) {B : ℝ} (hb : ∀ y, |g y| ≤ B) (t : ℝ) :
    |mixed T b a x h t| ≤ B^2 * (normSq x + normSq h) := by
  have := prob_eq X (Links X d) ht
  have p (x) := (path_power hd ha ht x hb).shifted
  have l := normSq_pos x
  have u := normSq_pos h
  have r := (cov_sq ((p x).lp 0) ((p h).lp t)).trans (mul_le_mul
    ((p x).bound _) ((p h).bound _) (ms_pos _ _) (by have := scale_nonneg X T x;positivity))
  rw [mixed,abs_div,abs_of_pos (density_pos ht),div_le_iff₀ (density_pos ht)]
  have m : 0 ≤ B^2*(normSq x+normSq h)*density X T := by unfold density;positivity
  rw [← abs_of_nonneg m,← sq_le_sq]
  refine r.trans ?_
  have z : normSq x * normSq h ≤ (normSq x+normSq h)^2 := by
    nlinarith [mul_nonneg l u]
  have v := mul_le_mul_of_nonneg_left z (sq_nonneg (B^2*density X T))
  unfold scale density at *
  linarith

end PureHeat.Frequency
