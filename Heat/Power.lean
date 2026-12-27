module

public import Heat.Period

/-! Phase averaging and stationarity, formulated directly for real sample paths. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Process

open Circuit

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {f g : Ξ → Ω → ℝ} {B : ℝ}

theorem slice_meas (h : Measurable (Function.uncurry f)) (x : Ξ) : Measurable (f x) :=
  h.comp (measurable_prodMk_left (x := x))

theorem ms_bundle_ae [SFinite μ] [IsFiniteMeasure ν] (hm : Measurable (Function.uncurry f))
    (hl : ∀ᵐ x ∂ν, MemLp (f x) 2 μ) (hb : ∀ᵐ x ∂ν, ms μ (f x) ≤ B) :
    MemLp (Function.uncurry f) 2 (ν.prod μ) := by
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable,
    integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable]
  refine ⟨hl.mono fun _ hx => hx.integrable_sq,?_⟩
  apply (integrable_const B).mono'
  · exact (hm.pow_const 2).norm.stronglyMeasurable.integral_prod_right'
      |>.aestronglyMeasurable
  · filter_upwards [hb] with x hx
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ)),Function.uncurry_apply_pair]
    exact (abs_of_nonneg (ms_pos μ (f x))).le.trans hx

theorem ms_bundle [SFinite μ] [IsFiniteMeasure ν] (hm : Measurable (Function.uncurry f))
    (hl : ∀ x, MemLp (f x) 2 μ) (hb : ∀ x, ms μ (f x) ≤ B) :
    MemLp (Function.uncurry f) 2 (ν.prod μ) :=
  ms_bundle_ae hm (ae_of_all _ hl) (ae_of_all _ hb)

theorem ms_disintegrate [SFinite μ] [SFinite ν]
    (hl : MemLp (Function.uncurry f) 2 (ν.prod μ)) :
    ms (ν.prod μ) (Function.uncurry f) = ∫ x, ms μ (f x) ∂ν :=
  integral_prod (fun z => Function.uncurry f z ^ 2) hl.integrable_sq

theorem cov_disintegrate [SFinite μ] [SFinite ν]
    (hl : MemLp (Function.uncurry f) 2 (ν.prod μ))
    (hg : MemLp (Function.uncurry g) 2 (ν.prod μ)) :
    cov (ν.prod μ) (Function.uncurry f) (Function.uncurry g) = ∫ x, cov μ (f x) (g x) ∂ν :=
  integral_prod (fun z => (Function.uncurry f z) * (Function.uncurry g z)) (hl.integrable_mul hg)

instance : IsProbabilityMeasure angle := by
  constructor
  simp [angle,Real.volume_Ioc]

/-- Square-integrable continuous sample paths, with a uniform bound on their second moments. -/
structure Power (μ : Measure Ω) (j : ℝ → Ω → ℝ) (B : ℝ) : Prop where
  meas : Measurable (Function.uncurry j)
  cont : ∀ z, Continuous fun t => j t z
  lp : ∀ t, MemLp (j t) 2 μ
  bound : ∀ t, ms μ (j t) ≤ B

variable {j : ℝ → Ω → ℝ} [SFinite μ]

theorem Power.shifted (h : Power μ j B) : Power (angle.prod μ) (shift j) B := by
  have hm : Measurable (Function.uncurry (shift j)) :=
    h.meas.comp (f := fun p : ℝ × ℝ × Ω => (p.2.1 + p.1, p.2.2)) (by fun_prop)
  have l (t : ℝ) : MemLp (shift j t) 2 (angle.prod μ) :=
    ms_bundle (f := fun x => j (x+t)) (slice_meas hm t)
      (fun _ => h.lp _) (fun _ => h.bound _)
  refine ⟨hm,fun z => (h.cont z.2).comp (continuous_const.add continuous_id),l,?_⟩
  intro t
  let f := fun x => j (x+t)
  have a : MemLp (Function.uncurry f) 2 (angle.prod μ) := l t
  change ms _ (Function.uncurry f) ≤ _
  rw [ms_disintegrate a]
  have i : Integrable (fun x => ms μ (f x)) angle := a.integrable_sq.integral_prod_left
  simpa using integral_mono i (integrable_const B) (fun x => h.bound (x+t))

def Steady (μ : Measure Ω) (j : ℝ → Ω → ℝ) :=
  ∀ t u, cov μ (j t) (j u) = K μ j (u-t)

theorem Power.steady (h : Power μ j B)
    (hp : ∀ t u, cov μ (j (t+1)) (j (u+1)) = cov μ (j t) (j u)) :
    Steady (angle.prod μ) (shift j) := by
  intro t u
  have e (v w : ℝ) : cov (angle.prod μ) (shift j v) (shift j w) =
      ∫ x in 0..1, cov μ (j (x+v)) (j (x+w)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact cov_disintegrate (f := fun x => j (x+v)) (g := fun x => j (x+w))
      (h.shifted.lp v) (h.shifted.lp w)
  rw [K,e,e]
  let F := fun x => cov μ (j x) (j (x + (u-t)))
  have p : Function.Periodic F 1 := by
    intro y
    unfold F
    rw [show y + 1 + (u-t) = y + (u-t) + 1 by ring,hp]
  have q := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) F t
  rw [zero_add,add_comm 1,p.intervalIntegral_add_eq _ 0,zero_add] at q
  simp only [F,show ∀ x, x+t+(u-t) = x+u by intro x;ring] at q
  simpa only [add_zero] using q

theorem Power.K_meas (h : Power μ j B) : Measurable (K μ j) := by
  have m : Measurable (fun p : ℝ × Ω => j 0 p.2 * j p.1 p.2) :=
    ((slice_meas h.meas 0).comp measurable_snd).mul h.meas
  exact (m.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

omit [SFinite μ] in
theorem Power.K_bound (h : Power μ j B) (t : ℝ) : |K μ j t| ≤ B := by
  have k := (cov_sq (h.lp 0) (h.lp t)).trans
    (mul_le_mul (h.bound 0) (h.bound t) (ms_pos _ _) ((ms_pos _ _).trans (h.bound 0)))
  rw [← sq] at k
  exact (sq_le_sq.mp k).trans (le_of_eq (abs_of_nonneg ((ms_pos _ _).trans (h.bound 0))))

end PureHeat.Process
