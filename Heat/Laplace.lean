module

public import Heat.Area

/-! A half-line Laplace transform of indefinite integrals, with absolute integrability. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Process

open Set
variable {s t r : ℝ} {f : ℝ → ℝ}

def regular (s : ℝ) (f : ℝ → ℝ) := Integrable (fun t => damp s t * f t) half

theorem damp_pos (s t : ℝ) : 0 < damp s t := Real.exp_pos _

theorem damp_int (hs : 0 < s) : Integrable (damp s) half :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) _

theorem damp_mass (hs : 0 < s) : (∫ t, damp s t ∂half) = 1/s := by
  unfold half damp
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
  simp

theorem primitive_meas (hf : Measurable f) : Measurable (primitive f) := by
  have hm : Measurable (fun p : ℝ × ℝ => (Ioc 0 p.1).indicator f p.2) := by
    simp only [Set.indicator,Set.mem_Ioc]
    apply Measurable.ite _ (hf.comp measurable_snd) measurable_const
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hn : Measurable (fun p : ℝ × ℝ => (Ioc p.1 0).indicator f p.2) := by
    simp only [Set.indicator,Set.mem_Ioc]
    apply Measurable.ite _ (hf.comp measurable_snd) measurable_const
    exact (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub
    (hn.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  simp only [integral_indicator measurableSet_Ioc] at h
  exact h

def tri (s : ℝ) (f : ℝ → ℝ) (t r : ℝ) := if r ≤ t then damp s t * f r else 0

theorem tri_row (s : ℝ) (f : ℝ → ℝ) (h : 0 ≤ t) :
    (∫ r, tri s f t r ∂half) = damp s t * primitive f t := by
  change (∫ r, (Iic t).indicator (fun r => damp s t * f r) r ∂half) = _
  rw [integral_indicator measurableSet_Iic,half,Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi,integral_const_mul,primitive,intervalIntegral.integral_of_le h]

theorem tri_col (hs : 0 < s) (f : ℝ → ℝ) (h : 0 < r) :
    (∫ t, tri s f t r ∂half) = damp s r * f r / s := by
  change (∫ t, (Ici r).indicator (fun t => damp s t * f r) t ∂half) = _
  have sub : Ici r ⊆ Ioi (0:ℝ) := fun _ ht => h.trans_le ht
  rw [integral_indicator measurableSet_Ici,half,Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr sub,integral_Ici_eq_integral_Ioi,integral_mul_const]
  unfold damp
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
  ring

theorem tri_int (hs : 0 < s) (hf : Measurable f) (hi : regular s f) :
    Integrable (Function.uncurry (tri s f)) (half.prod half) := by
  have hm : Measurable (Function.uncurry (tri s f)) := by
    apply Measurable.ite (measurableSet_le measurable_snd measurable_fst) _ measurable_const
    unfold damp; fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · apply ae_of_all
    intro r
    exact ((damp_int hs).mul_const (f r)).indicator measurableSet_Ici
  · refine (hi.norm.div_const s).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have e (t) : ‖tri s f t r‖ = tri s (fun x => |f x|) t r := by
      unfold tri
      split
      · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (damp_pos _ _)]
      · simp
    simp only [Function.uncurry_apply_pair,e,tri_col hs _ (show 0 < r from hr),Real.norm_eq_abs,
      abs_mul,abs_of_pos (damp_pos _ _)]

theorem lap_primitive (hs : 0 < s) (hf : Measurable f) (hi : regular s f) :
    regular s (primitive f) ∧ lap s (primitive f) = lap s f / s := by
  have h := tri_int hs hf hi
  have e : (fun t => ∫ r, tri s f t r ∂half) =ᵐ[half] fun t => damp s t * primitive f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tri_row s f (le_of_lt ht)
  refine ⟨h.integral_prod_left.congr e,?_⟩
  unfold lap
  rw [← integral_congr_ae e,integral_integral_swap h,← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact tri_col hs f hr

theorem lap_time (hs : 0 < s) : regular s id ∧ lap s id = 1 / s^2 := by
  have p : primitive (fun _ => 1) = id := by ext t; simp [primitive]
  have e := lap_primitive hs (f := fun _ => 1) measurable_const ((damp_int hs).mul_const 1)
  rw [p] at e
  refine ⟨e.1,e.2.trans ?_⟩
  simp only [lap,mul_one,damp_mass hs]; ring

theorem lap_affine (hs : 0 < s) (x y : ℝ) :
    regular s (fun t => x*t + y) ∧ lap s (fun t => x*t + y) = x/s^2 + y/s := by
  obtain ⟨h,k⟩ := lap_time hs
  have r (t) : damp s t * (x*t + y) = x*(damp s t * id t) + y*damp s t := by simp;ring
  have a := h.const_mul x
  have b := (damp_int hs).const_mul y
  unfold lap regular
  simp_rw [r]
  refine ⟨a.add b,?_⟩
  rw [integral_add a b,integral_const_mul, integral_const_mul,damp_mass hs]
  unfold lap at k
  rw [k]; ring

theorem regular_bounded (hs : 0 < s) (hf : Measurable f) {B : ℝ}
    (hb : ∀ t, |f t| ≤ B) : regular s f := by
  refine ((damp_int hs).mul_const B).mono' (by unfold damp; fun_prop) ?_
  apply ae_of_all; intro t
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (damp_pos _ _)]
  exact mul_le_mul_of_nonneg_left (hb t) (damp_pos _ _).le

theorem lap_mono {f g : ℝ → ℝ} (hf : regular s f) (hg : regular s g)
    (h : ∀ t, 0 ≤ t → f t ≤ g t) : lap s f ≤ lap s g := by
  apply integral_mono_ae hf hg
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_le_mul_of_nonneg_left (h r (le_of_lt hr)) (damp_pos _ _).le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {B : ℝ} {j : ℝ → Ω → ℝ}

def variance (μ : Measure Ω) (j : ℝ → Ω → ℝ) (t : ℝ) := ms μ (area j t)

theorem Power.einstein (h : Power μ j B) (hp : Steady μ j) (hs : 0 < s) :
    regular s (variance μ j) ∧ lap s (variance μ j) = 2 * lap s (K μ j) / s^2 := by
  obtain ⟨i,e⟩ := lap_primitive hs h.K_meas (regular_bounded hs h.K_meas h.K_bound)
  obtain ⟨k,d⟩ := lap_primitive hs (primitive_meas h.K_meas) i
  have q : (fun t => 2*(damp s t * primitive (primitive (K μ j)) t)) =ᵐ[half]
      (fun t => damp s t * variance μ j t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [variance,h.green hp (le_of_lt ht)]; ring
  refine ⟨(k.const_mul 2).congr q,?_⟩
  rw [lap,← integral_congr_ae q,integral_const_mul,← lap,d,e]
  ring

theorem Power.passivity (h : Power μ j B) (hp : Steady μ j) (hs : 0 < s) :
    0 ≤ lap s (K μ j) := by
  have p : 0 ≤ lap s (variance μ j) :=
    integral_nonneg fun _ => mul_nonneg (damp_pos _ _).le (ms_pos _ _)
  rw [(h.einstein hp hs).2] at p
  field_simp at p
  linarith

end PureHeat.Process
