module

public import Heat.Innovations

/-! The normalized smooth profile in the physical definition of energy and current. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Band

open intervalIntegral

theorem eps_pos : 0 < eps := by norm_num [eps]

theorem raw_smooth (n : ℕ∞) : ContDiff ℝ n raw :=
  expNegInvGlue.contDiff.comp (f := fun x : ℝ => 1-(x/eps)^2) (by fun_prop)

theorem raw_cont : Continuous raw := (raw_smooth 1).continuous

theorem mass_pos : 0 < mass := by
  refine integral_pos (by linarith [eps_pos]) raw_cont.continuousOn
    (fun _ _ => expNegInvGlue.nonneg _) ⟨0,⟨by linarith [eps_pos],eps_pos.le⟩,?_⟩
  exact expNegInvGlue.pos_of_pos (by norm_num)

theorem g_smooth (n : ℕ∞) : ContDiff ℝ n g := (raw_smooth n).div_const mass

@[fun_prop] theorem g_cont : Continuous g := (g_smooth 1).continuous

theorem g_nonneg (x : ℝ) : 0 ≤ g x := div_nonneg (expNegInvGlue.nonneg _) mass_pos.le

theorem g_off {x : ℝ} (h : x ≤ -eps ∨ eps ≤ x) : g x = 0 := by
  have e : 1-(x/eps)^2 ≤ 0 := by
    rcases h with h|h
    · have a : x/eps ≤ -1 := (div_le_iff₀ eps_pos).mpr (by linarith)
      nlinarith
    · have a : 1 ≤ x/eps := (le_div_iff₀ eps_pos).mpr (by linarith)
      nlinarith
  rw [g,raw,expNegInvGlue.zero_of_nonpos e,zero_div]

theorem g_pos {x : ℝ} (h : |x| < eps) : 0 < g x := by
  refine div_pos (expNegInvGlue.pos_of_pos ?_) mass_pos
  have a : |x/eps| < 1 := by
    rw [abs_div,abs_of_pos eps_pos,div_lt_iff₀ eps_pos]; linarith
  rcases abs_lt.mp a with ⟨l,r⟩
  nlinarith

theorem g_int (a b : ℝ) : IntervalIntegrable g volume a b :=
  g_cont.intervalIntegrable _ _

theorem G_deriv (x : ℝ) : HasDerivAt G (g x) x :=
  integral_hasDerivAt_right (g_int _ _) g_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    g_cont.continuousAt

@[fun_prop] theorem G_cont : Continuous G := continuous_iff_continuousAt.mpr
  fun x => (G_deriv x).continuousAt

theorem integral_g (a b : ℝ) : (∫ x in a..b, g x) = G b - G a :=
  eq_sub_of_add_eq' (integral_add_adjacent_intervals (g_int _ _) (g_int _ _))

theorem g_unit : (∫ x in -eps..eps, g x) = 1 := by
  unfold g
  rw [intervalIntegral.integral_div]
  exact div_self mass_pos.ne'

theorem G_left {x : ℝ} (h : x ≤ -eps) : G x = 0 := by
  have e : (∫ t in -eps..x, g t) = ∫ _ in -eps..x, (0:ℝ) := by
    refine integral_congr ?_
    rw [Set.uIcc_of_ge h]
    exact fun t ht => g_off (.inl ht.2)
  simpa [G] using e

theorem G_right {x : ℝ} (h : eps ≤ x) : G x = 1 := by
  have e : (∫ t in eps..x, g t) = ∫ _ in eps..x, (0:ℝ) := by
    refine integral_congr ?_
    rw [Set.uIcc_of_le h]
    exact fun t ht => g_off (.inr ht.1)
  rw [integral_g,show G eps = 1 from g_unit] at e
  simpa [sub_eq_zero] using e

theorem G_mono : Monotone G := by
  intro a b h
  rw [← sub_nonneg,← integral_g]
  exact integral_nonneg h fun _ _ => g_nonneg _

theorem G_range (x : ℝ) : G x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rcases le_total x (-eps) with h|h
    · exact (G_left h).ge
    · exact (G_left le_rfl).ge.trans (G_mono h)
  · rcases le_total eps x with h|h
    · exact (G_right h).le
    · exact (G_mono h).trans (G_right le_rfl).le

theorem dG_off {x : ℝ} (h : x ≤ -eps ∨ eps ≤ x) : dG x = 0 := by
  rcases h with h|h
  · rw [dG,G_left h,ite_eq_right (by linarith [eps_pos]),sub_zero]
  · rw [dG,G_right h,ite_eq_left (by linarith [eps_pos]),sub_self]

theorem dG_bound (x : ℝ) : |dG x| ≤ 1 := by
  obtain ⟨a,b⟩ := G_range x
  rw [dG,abs_le]; split <;> constructor <;> linarith

theorem g_bound : ∃ B : ℝ, 0 < B ∧ ∀ x, |g x| ≤ B := by
  obtain ⟨B,h⟩ := (isCompact_Icc (a := -eps) (b := eps)).exists_bound_of_continuousOn
    g_cont.continuousOn
  refine ⟨max 1 B, lt_max_of_lt_left zero_lt_one,fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-eps) eps
  · rw [← Real.norm_eq_abs]; exact (h x hx).trans (le_max_right _ _)
  · rw [g_off (by simp [Set.mem_Icc] at hx; exact le_or_gt x (-eps) |>.imp_right fun q =>
      (hx q.le).le),abs_zero]
    exact le_max_of_le_left zero_le_one

end PureHeat.Band
