module

public import Heat.SectionMeas

/-! An arbitrary angular mixture. All bounds hold on each fiber separately. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Circuit Band Classical Process

variable {X : Type*} [Fintype X] {d : ℕ} {b : Moves X d} {T t s : ℝ}

theorem path_env (hd : dimensions d) (b : Moves X d) (h : Fin d → ℝ) :
    Measurable (Function.uncurry fun t (z : Heights b × PhaseSpace X d) => path b z.1.1 h t z.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro z
    exact flux_cont (z.1.2.spacing hd) _ _ _
  intro t
  let A := fun z : Heights b × PhaseSpace X d => phase d z.1.1
  have hA (e) : Measurable fun z => A z e := by
    exact ((measurable_pi_apply e.1).comp (measurable_subtype_coe.comp measurable_fst)).add_const _
  have hs (z) : Spaced (wiring b) (A z) := z.1.2.spacing hd
  have m := Env.section_meas hA hs 0 (t-0) measurable_snd
  unfold path J flux current
  exact Finset.measurable_fun_sum _ fun e _ => measurable_const.mul (Env.train_meas hA hs m
    g_cont.measurable _ _)

theorem corr_meas (hd : dimensions d) (ht : 0 < T) (b : Moves X d) (h : Fin d → ℝ) :
    Measurable fun p : ℝ × Heights b => correlation T b p.2.1 h p.1 := by
  have := prob_eq X (Links X d) ht
  let F := fun (t : ℝ × Heights b → ℝ) (p : (ℝ × Heights b) × sample X d) =>
    stationary b p.1.2.1 h (t p.1) p.2
  have m {t : ℝ × Heights b → ℝ} (hm : Measurable t) : Measurable (F t) :=
    (path_env hd b h).comp
      (f := fun p : (ℝ × Heights b) × sample X d => (p.2.1 + t p.1,p.1.2,p.2.2)) (by fun_prop)
  have r := (m (t := fun _ => 0) measurable_const).mul (m measurable_fst)
  exact (r.stronglyMeasurable.integral_prod_right' (ν := base X d T)).measurable.div_const _

theorem lap_corr (T : ℝ) (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (s : ℝ) :
    lap s (correlation T b a h) = green T b a h s := by
  simp only [lap,green,correlation,← mul_div_assoc,integral_div]

theorem corr_bound [Nonempty X] (hd : dimensions d) {a : X → ℝ} (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) {B : ℝ} (hb : ∀ y, |g y| ≤ B) (t : ℝ) :
    |correlation T b a h t| ≤ B^2 * normSq h := by
  have := prob_eq X (Links X d) ht
  have p : Power (eqLaw X (Links X d) T) (path b a h) (B^2 * scale X T h) :=
    ⟨path_joint hd ha h,fun z => flux_cont (ha.spacing hd) _ 0 z,
      path_L2 hd ha ht h,path_ms hd ha ht h hb⟩
  rw [correlation,abs_div,abs_of_pos (density_pos ht),div_le_iff₀ (density_pos ht)]
  refine (p.shifted.K_bound t).trans (le_of_eq ?_)
  unfold scale density; ring

variable (ν : Measure (Heights b)) [IsProbabilityMeasure ν]

theorem av_meas (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) :
    Measurable (averaged T b ν h) :=
  ((corr_meas hd ht b h).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

variable [Nonempty X]

theorem corr_int (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (t : ℝ) :
    Integrable (fun a => correlation T b a.1 h t) ν := by
  obtain ⟨B,_,hb⟩ := g_bound
  refine (integrable_const (B^2 * normSq h)).mono'
    ((corr_meas hd ht b h).comp (measurable_prodMk_left (x := t))).aestronglyMeasurable ?_
  exact ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact corr_bound hd a.2 ht h hb t

theorem av_bound (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) (t : ℝ) : |averaged T b ν h t| ≤ B^2 * normSq h := by
  rw [averaged,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have e := integral_mono (corr_int ν hd ht h t).norm (integrable_const (B^2 * normSq h))
    (fun a => by rw [Real.norm_eq_abs]; exact corr_bound hd a.2 ht h hb t)
  simpa using e

theorem av_lap (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (hs : 0 < s) :
    Integrable (fun a => openK T b a.1 h s) ν ∧
    lap s (averaged T b ν h) = ∫ a, openK T b a.1 h s ∂ν := by
  let F := fun t (a : Heights b) => damp s t * correlation T b a.1 h t
  obtain ⟨B,_,hb⟩ := g_bound
  have m : Measurable (Function.uncurry F) :=
    (show Measurable (fun p : ℝ × Heights b => damp s p.1) by unfold damp; fun_prop).mul
      (corr_meas hd ht b h)
  have i : Integrable (Function.uncurry F) (half.prod ν) := by
    have q : Integrable (fun p => damp s p.1 * (B^2 * normSq h)) (half.prod ν) :=
      ((damp_int hs).mul_const (B^2 * normSq h)).comp_fst ν
    refine q.mono' m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry,F,Real.norm_eq_abs,abs_mul,abs_of_pos (damp_pos _ _)]
    exact mul_le_mul_of_nonneg_left (corr_bound hd p.2.2 ht h hb _) (damp_pos _ _).le
  have e (a : Heights b) : (∫ t, F t a ∂half) = openK T b a.1 h s :=
    (lap_corr _ _ _ _ _).trans (open_eq hd a.2 ht h hs).symm
  have q : Integrable (fun a => ∫ t, F t a ∂half) ν := i.integral_prod_right
  simp_rw [e] at q
  refine ⟨q,?_⟩
  have z := integral_integral_swap i
  simp_rw [e] at z
  simpa only [F,integral_const_mul,averaged,lap] using z

theorem av_rate (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (hs : 0 < s) (hk : s ≤ 1) :
    |lap s (averaged T b ν h) - normSq h / 2| ≤ 35 * Real.sqrt s * normSq h / 2 := by
  obtain ⟨i,e⟩ := av_lap ν hd ht h hs
  rw [e,abs_le]
  constructor
  · have p := integral_mono (integrable_const (normSq h / 2 - 35 * Real.sqrt s * normSq h / 2)) i
      (fun a => by dsimp;linarith [(abs_le.mp (open_rate hd a.2 ht h hs hk)).1])
    simp at p; linarith
  · have p := integral_mono i (integrable_const (normSq h / 2 + 35 * Real.sqrt s * normSq h / 2))
      (fun a => by dsimp;linarith [(abs_le.mp (open_rate hd a.2 ht h hs hk)).2])
    simp at p; linarith

end PureHeat.Lattice
