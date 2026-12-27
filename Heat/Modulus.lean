module

public import Heat.Regularity

/-! A volume-independent modulus for physical Green–Kubo correlations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Circuit Band Classical Process

variable {X : Type*} [Fintype X] {d : ℕ} {b : Moves X d} {a : X → ℝ} {T t u L B : ℝ}

theorem path_power (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (hb : ∀ y, |g y| ≤ B) :
    Power (eqLaw X (Links X d) T) (path b a h) (B^2 * scale X T h) :=
  ⟨path_joint hd ha h,fun z => flux_cont (ha.spacing hd) _ 0 z,
      path_L2 hd ha ht h,path_ms hd ha ht h hb⟩

theorem stationary_increment (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hl : 0 < L) (hc : SmoothBound L) (h : Fin d → ℝ) (hu : |u-t| ≤ eps) :
    ms (base X d T) (fun z => stationary b a h u z - stationary b a h t z) ≤
      (L * |u-t|)^2 * scale X T h := by
  have := prob_eq X (Links X d) ht
  obtain ⟨_,p⟩ := powers hd ha ht h
  let f := fun (r : ℝ) (z : PhaseSpace X d) => path b a h (r+u) z - path b a h (r+t) z
  let μ := eqLaw X (Links X d) T
  have l : MemLp (Function.uncurry f) 2 (angle.prod μ) :=
    (p.shifted.lp u).sub (p.shifted.lp t)
  change ms _ (Function.uncurry f) ≤ _
  rw [ms_disintegrate l]
  have i : Integrable (fun r => ms μ (f r)) angle := l.integrable_sq.integral_prod_left
  have k (r : ℝ) : ms μ (f r) ≤ (L * |u-t|)^2 * scale X T h := by
    have g := increment_bound (ha.spacing hd) ht hl hc (drive h)
      (t := r+t) (u := r+u) (by simpa using hu)
    rw [sum_drive,add_sub_add_left_eq_sub] at g
    exact g.trans (le_of_eq (by unfold scale;ring))
  simpa using integral_mono i (integrable_const _) k

variable [Nonempty X]

theorem corr_modulus (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hl : 0 < L) (hc : SmoothBound L) (bp : 0 < B) (hb : ∀ y, |g y| ≤ B)
    (h : Fin d → ℝ) (hu : |u-t| ≤ eps) :
    |correlation T b a h u - correlation T b a h t| ≤ B*L*normSq h * |u-t| := by
  have := prob_eq X (Links X d) ht
  have p := (path_power hd ha ht h hb).shifted
  let μ := base X d T
  let J := stationary b a h
  have l (t) : MemLp (J t) 2 μ := p.lp t
  have r : MemLp (fun z => J u z - J t z) 2 μ := (l u).sub (l t)
  have f := (cov_sq (l 0) r).trans (mul_le_mul (p.bound 0)
    (stationary_increment hd ha ht hl hc h hu) (ms_pos _ _) (by
      have := scale_nonneg X T h; positivity))
  have q : |cov μ (J 0) (fun z => J u z - J t z)| ≤ B*L*normSq h * |u-t| * density X T := by
    have k := normSq_pos h
    have z : 0 ≤ B*L*normSq h * |u-t| * density X T := by
      unfold density; positivity
    rw [← abs_of_nonneg z,← sq_le_sq]
    exact f.trans (le_of_eq (by unfold scale density;ring))
  unfold correlation K
  rw [div_sub_div_same,abs_div,abs_of_pos (density_pos ht),div_le_iff₀ (density_pos ht)]
  rwa [cov_sub_right (l _) (l _) (l _)] at q

theorem av_modulus (ν : Measure (Heights b)) [IsProbabilityMeasure ν]
    (hd : dimensions d) (ht : 0 < T) (hl : 0 < L) (hc : SmoothBound L)
    (bp : 0 < B) (hb : ∀ y, |g y| ≤ B) (h : Fin d → ℝ) (hu : |u-t| ≤ eps) :
    |averaged T b ν h u - averaged T b ν h t| ≤ B*L*normSq h * |u-t| := by
  have p := corr_int ν hd ht h u
  have q := corr_int ν hd ht h t
  rw [averaged,averaged,← integral_sub p q,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have r := integral_mono (p.sub q).norm (integrable_const (B*L*normSq h * |u-t|))
    (fun a => by rw [Real.norm_eq_abs]; exact corr_modulus hd a.2 ht hl hc bp hb h hu)
  simpa using r

end PureHeat.Lattice
