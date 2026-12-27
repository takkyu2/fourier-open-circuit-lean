module

public import Heat.Averaging

/-! A uniform modulus in lag. The whole support fits in one matching for nearby observations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Band

open Clock Circuit Classical

variable {X E : Type*} {w : Wiring X E} {a : E → ℝ} {t u T L : ℝ} {e : E}

def contrast (a : E → ℝ) (e : E) (t u : ℝ) :=
  ∑ m ∈ returns a e (t-eps-eps) (t+eps+eps), (g (u - (a e + m)) - g (t - (a e + m)))

theorem wide_step (t : ℝ) : t+eps+eps ≤ t-eps-eps+step := by
  unfold step eps; linarith

theorem contrast_off (he : e ∉ active a (t-eps-eps) (t+eps+eps)) (u : ℝ) :
    contrast a e t u = 0 := sum_eq_zero fun m hm => (he ⟨m,(mem_returns _).mp hm⟩).elim

theorem contrast_bound (hs : Spaced w a) (hl : 0 < L) (hc : SmoothBound L) (t u : ℝ) (e : E) :
    |contrast a e t u| ≤ L * |u-t| := by
  by_cases he : e ∈ active a (t-eps-eps) (t+eps+eps)
  · obtain ⟨m,hm⟩ := he
    rw [contrast,sum_eq_single_of_mem m ((mem_returns _).mpr hm)]
    · simpa only [sub_sub_sub_cancel_right] using hc (u - (a e + m)) (t - (a e + m))
    · exact fun n hn ne => (ne (hs.unique (wide_step t) ((mem_returns _).mp hn) hm)).elim
  · rw [contrast_off he,abs_zero]; positivity

theorem train_increment (hs : Spaced w a) (e : E) (hu : |u-t| ≤ eps)
    (z : Config X E) :
    train w a g e 0 u z - train w a g e 0 t z =
      contrast a e t u * transfer w e (route w a 0 (t-eps-eps) z) := by
  have b := abs_le.mp hu
  rw [train_wide g_off w a e 0 (show t-eps ≤ u by linarith) (show u ≤ t+eps by linarith),
    train_wide g_off w a e 0 (show t-eps ≤ t by linarith [eps_pos])
      (show t ≤ t+eps by linarith [eps_pos]),contrast,← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have h := (mem_returns _).mp hm
  rw [← sub_mul,← hs.input_via 0 (t-eps-eps),hs.read h.1 (h.2.trans (wide_step t))]
  rfl

variable [Fintype E] [Countable X]

theorem increment_bound (hs : Spaced w a) (ht : 0 < T) (hl : 0 < L) (hc : SmoothBound L)
    (x : E → ℝ) (hu : |u-t| ≤ eps) :
    ms (eqLaw X E T) (fun z => flux w a x u (route w a 0 u z) - flux w a x t (route w a 0 t z)) ≤
    (L*|u-t|)^2 * ((∑ e, x e^2)*T^2) := by
  let y := fun e => x e * contrast a e t u
  let U := fun e z => y e * transfer w e z
  let V := fun z => ∑ e, U e z
  let μ := eqLaw X E T
  have l (e) (_ : e ∈ (univ : Finset E)) : MemLp (U e) 2 μ := (transfer_L2 w e ht).const_mul _
  have m : Measurable V := by unfold V U; fun_prop
  have o (e : E) (_ : e ∈ (univ : Finset E)) (f) (_ : f ∈ (univ : Finset E))
      (ne : e ≠ f) : cov μ (U e) (U f) = 0 := by
    unfold U μ
    rw [cov_mul_left,cov_mul_right]
    by_cases he : e ∈ active a (t-eps-eps) (t+eps+eps)
    · by_cases hf : f ∈ active a (t-eps-eps) (t+eps+eps)
      · rw [transfer_other ht (hs.active_matching (wide_step _)) he hf ne,mul_zero,mul_zero]
      · simp [y,contrast_off hf]
    · simp [y,contrast_off he]
  have f : (fun z => flux w a x u (route w a 0 u z) - flux w a x t (route w a 0 t z)) =
      fun z => V (route w a 0 (t-eps-eps) z) := by
    ext1 z
    simp only [flux,current,train_via hs,← sum_sub_distrib,← mul_sub,train_increment hs _ hu,
      V,U,y,mul_assoc]
  rw [f,ms_push (hs.mp ht _ _) m]
  unfold V
  rw [ms_orthogonal univ l o,sum_mul,mul_sum]
  refine sum_le_sum fun e _ => ?_
  unfold U y
  rw [ms_const_mul,transfer_ms w e ht,mul_pow]
  have h := sq_le_sq.mpr ((contrast_bound hs hl hc t u e).trans (le_abs_self _))
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ x e^2 * T^2 by positivity)]

end PureHeat.Band
