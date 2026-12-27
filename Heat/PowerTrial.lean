module

public import Heat.Laplace

/-! A finite Laplace bound for pairing the current with an arbitrary square-integrable field. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Process


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {s t B : ℝ} {j : ℝ → Ω → ℝ} {f : Ω → ℝ}

theorem Power.pair_meas (h : Power μ j B) (m : Measurable f) :
    Measurable (fun t => cov μ (j t) f) := by
  have k : Measurable (fun x : ℝ × Ω => j x.1 x.2 * f x.2) :=
    h.meas.mul (m.comp measurable_snd)
  exact (k.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

theorem Power.pair_regular (hs : 0 < s) (h : Power μ j B) (m : Measurable f) (l : MemLp f 2 μ) :
    regular s (fun t => cov μ (j t) f) := by
  refine regular_bounded (B:=B + ms μ f) hs (h.pair_meas m) fun t => ?_
  have a := ms_pos μ f
  have b := ms_pos μ (j t)
  have k := (cov_sq (h.lp t) l).trans (mul_le_mul_of_nonneg_right (h.bound t) a)
  apply le_of_sq_le_sq _ (add_nonneg (b.trans (h.bound t)) a)
  rw [sq_abs]
  nlinarith [sq_nonneg (B-ms μ f)]

theorem Power.trial (hs : 0 < s) (h : Power μ j B) (u : Steady μ j)
    (m : Measurable f) (l : MemLp f 2 μ) (a : ℝ) :
    2*a*lap s (fun t => cov μ (j t) f) ≤ 2*lap s (K μ j)/s + a^2*ms μ f := by
  let C := fun t => cov μ (j t) f
  obtain ⟨i,e⟩ := lap_primitive hs (h.pair_meas m) (h.pair_regular hs m l)
  obtain ⟨v,w⟩ := h.einstein u hs
  have k : ∀ᵐ t ∂half, (2*a)*(damp s t * primitive C t) ≤
      damp s t * variance μ j t + damp s t * (a^2*ms μ f) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have p : 0 ≤ t := le_of_lt ht
    have b := ms_pos μ (fun z => area j t z - a*f z)
    rw [ms_sub (h.area_lp p).1 (l.const_mul a),ms_const_mul,cov_mul_right,h.area_cov p m l] at b
    rw [← mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by unfold variance primitive C;linarith) (damp_pos _ _).le
  have r := integral_mono_ae (i.const_mul (2*a)) (v.add ((damp_int hs).mul_const _)) k
  simp only [Pi.add_apply] at r
  rw [integral_const_mul,integral_add v ((damp_int hs).mul_const _),
    integral_mul_const,damp_mass hs,← lap,← lap,e,w] at r
  field_simp at r ⊢
  linarith

theorem Power.pair_sq (hs : 0 < s) (h : Power μ j B) (u : Steady μ j)
    (m : Measurable f) (l : MemLp f 2 μ) :
    s * (lap s (fun t => cov μ (j t) f))^2 ≤ 2*lap s (K μ j)*ms μ f := by
  rcases (ms_pos μ f).eq_or_lt with e|p
  · have k (t : ℝ) : cov μ (j t) f = 0 := by
      have r := cov_sq (h.lp t) l
      rw [← e,mul_zero] at r
      exact sq_eq_zero_iff.mp (le_antisymm r (sq_nonneg _))
    simp [lap,k,← e]
  have r := h.trial hs u m l (lap s (fun t => cov μ (j t) f) / ms μ f)
  field_simp at r
  linarith

end PureHeat.Process
