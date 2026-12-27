module

public import Heat.FrequencyScale

/-! One modulated pulse with and without an upper time cutoff. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

def toneAt (ω θ z y : ℝ) := g y * cos (θ+ω*(y-z))
def front (ω θ M z : ℝ) := ∫ y in -eps..M+z, toneAt ω θ z y
def wave (ω θ z : ℝ) := ∫ y in -eps..eps, toneAt ω θ z y

@[fun_prop] theorem toneAt_cont (ω θ z : ℝ) : Continuous (toneAt ω θ z) := by
  unfold toneAt; fun_prop

theorem front_early (p : M+v ≤ -eps) : front ω θ M v = 0 := by
  rw [front,← intervalIntegral.integral_zero (a:=-eps) (b:=M+v) (μ:=volume) (E:=ℝ)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_ge p]
  intro y hy
  simp [toneAt,g_off (Or.inl hy.2)]

theorem front_late (p : eps ≤ M+v) : front ω θ M v = wave ω θ v := by
  have h : (∫ y in eps..M+v, toneAt ω θ v y) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=eps) (b:=M+v) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le p]
    intro y hy
    simp [toneAt,g_off (Or.inr hy.1)]
  rw [front,← intervalIntegral.integral_add_adjacent_intervals
    ((toneAt_cont ω θ v).intervalIntegrable _ eps)
    ((toneAt_cont ω θ v).intervalIntegrable _ _),h,add_zero,wave]

theorem front_bound (ω θ M v : ℝ) : |front ω θ M v| ≤ 1 := by
  rcases le_total (M+v) (-eps) with p|p
  · simp [front_early p]
  rw [front,← Real.norm_eq_abs]
  have h (u) : ‖toneAt ω θ v u‖ ≤ g u := by
    rw [Real.norm_eq_abs,toneAt,abs_mul,abs_of_nonneg (g_nonneg u)]
    exact mul_le_of_le_one_right (g_nonneg _) (abs_cos_le_one _)
  exact (intervalIntegral.norm_integral_le_of_norm_le p
    (ae_of_all _ fun u _ => h u) (g_int _ _)).trans (G_range _).2

theorem wave_difference (hw : 0 ≤ ω) (θ z y : ℝ) :
    |wave ω θ z - wave ω θ y| ≤ ω*|z-y| := by
  have h (r : ℝ) : ‖toneAt ω θ z r - toneAt ω θ y r‖ ≤ g r * (ω*|z-y|) := by
    rw [Real.norm_eq_abs,toneAt,toneAt,← mul_sub,abs_mul,abs_of_nonneg (g_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (g_nonneg _)
    refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
    rw [show θ+ω*(r-z)-(θ+ω*(r-y)) = ω*(y-z) by ring,abs_mul,abs_of_nonneg hw,abs_sub_comm]
  rw [wave,wave,← intervalIntegral.integral_sub
    ((toneAt_cont ..).intervalIntegrable _ _) ((toneAt_cont ..).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le (by linarith [eps_pos])
    (ae_of_all _ fun r _ => h r) ((g_int _ _).mul_const _)).trans_eq
      (by rw [intervalIntegral.integral_mul_const,g_unit,one_mul])


theorem beats_wave (ω θ β z : ℝ) :
    wave ω (θ+β) z - wave ω (θ-β) z = 2*sin β * wave ω (θ+π/2) z := by
  rw [wave,wave,wave,← intervalIntegral.integral_sub
    ((toneAt_cont ..).intervalIntegrable _ _) ((toneAt_cont ..).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  let v := θ + ω*(r-z)
  simp only [toneAt]
  rw [show θ+β+ω*(r-z) = v+β by unfold v;ring,show θ-β+ω*(r-z) = v-β by unfold v;ring,
    show θ+π/2+ω*(r-z) = v+π/2 by unfold v;ring,cos_add_pi_div_two,cos_add,cos_sub]
  ring

theorem wave_translate (ω θ z v : ℝ) :
    wave ω θ (z-v) = wave ω (θ+ω*v) z := by
  unfold wave
  apply intervalIntegral.integral_congr
  intro r _
  unfold toneAt
  rw [show θ+ω*(r-(z-v)) = θ+ω*v+ω*(r-z) by ring]

theorem sin_lower {u : ℝ} (hp : 0 ≤ u) (hu : u ≤ 1) : u/2 ≤ sin u := by
  have k := Real.sin_bound (show |u| ≤ 1 by rwa [abs_of_nonneg hp])
  rw [abs_of_nonneg hp] at k
  have t (n : ℕ) : u^(n+1) ≤ u :=
    (pow_succ u n).le.trans (mul_le_of_le_one_left hp (pow_le_one₀ hp hu))
  linarith [(abs_le.mp k).1,show u^3 ≤ u from t 2,show u^5 ≤ u from t 4]

theorem front_difference (ω θ M L z : ℝ) :
    (∫ t in M..L, cos (θ+ω*t)*g (t+z)) = front ω θ L z - front ω θ M z := by
  rw [front,front,eq_sub_iff_add_eq']
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((toneAt_cont ω θ z).intervalIntegrable (-eps) (M+z)) ((toneAt_cont ω θ z).intervalIntegrable (M+z) (L+z))]
  congr 1
  rw [← intervalIntegral.integral_comp_add_right]
  exact intervalIntegral.integral_congr fun y _ => by simp [toneAt,mul_comm]

end PureHeat.Frequency
