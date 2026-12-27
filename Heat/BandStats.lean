module

public import Heat.Pulses

/-! Disjointness in a band gives extensive second moments including at nonsynchronous endpoints. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Band

open Gate Clock Circuit Product Classical
variable {X E : Type*} {w : Wiring X E} {a : E → ℝ} {e f : E} {t : ℝ}

theorem get_other {S : Set E} (hm : w.Matching S) (he : e ∈ S) (hf : f ∈ S)
    (hn : e ≠ f) (s : Config X E) (q : Gate.State) :
    w.get (plug w e s q) f = w.get s f := by
  have n₁ : w.src f ≠ w.src e := fun h => hn (hm.1 hf he h).symm
  have n₂ : w.dst f ≠ w.dst e := fun h => hn (hm.2 hf he h).symm
  simp [Wiring.get,plug,install,n₁,n₂,hn.symm]

theorem transfer_other {S : Set E} {T : ℝ} (ht : 0 < T) (hm : w.Matching S)
    (he : e ∈ S) (hf : f ∈ S) (hn : e ≠ f) :
    cov (eqLaw X E T) (transfer w e) (transfer w f) = 0 := by
  have := joint_prob ht
  have := prob_eq X E ht
  rw [← cov_push (plug_preserving w e ht) (measurable_transfer w e) (measurable_transfer w f)]
  change (∫ p, delta (w.get (plug w e p.2 p.1) e) * delta (w.get (plug w e p.2 p.1) f)
    ∂(joint T).prod (eqLaw X E T)) = 0
  simp only [get_plug,get_other hm he hf hn]
  change (∫ p, delta p.1 * transfer w f p.2 ∂(joint T).prod (eqLaw X E T)) = 0
  rw [integral_prod_mul delta (transfer w f),transfer_mean w f ht,mul_zero]

theorem eps_step (t : ℝ) : t+eps ≤ t-eps+step := by unfold eps step; linarith

def tone (a : E → ℝ) (F : ℝ → ℝ) (t : ℝ) (e : E) :=
  ∑ m ∈ returns a e (t-eps) (t+eps), F (t - (a e + m))

theorem tone_eq (hs : Spaced w a) (F : ℝ → ℝ) {m : ℤ}
    (h : a e + m ∈ Set.Ioc (t-eps) (t+eps)) : tone a F t e = F (t - (a e + m)) := by
  unfold tone
  rw [sum_eq_single_of_mem m ((mem_returns _).mpr h)]
  exact fun n hn ne => (ne (hs.unique (eps_step t) ((mem_returns _).mp hn) h)).elim

theorem tone_off (F : ℝ → ℝ) (he : e ∉ active a (t-eps) (t+eps)) : tone a F t e = 0 :=
  sum_eq_zero fun m hm => (he ⟨m,(mem_returns _).mp hm⟩).elim

theorem tone_bound (hs : Spaced w a) {F : ℝ → ℝ} {B : ℝ}
    (hb : ∀ x, |F x| ≤ B) (t : ℝ) (e : E) : |tone a F t e| ≤ B := by
  by_cases he : e ∈ active a (t-eps) (t+eps)
  · obtain ⟨m,hm⟩ := he; rw [tone_eq hs F hm]; exact hb _
  · rw [tone_off F he,abs_zero]; exact (abs_nonneg _).trans (hb 0)

theorem sample (hs : Spaced w a) (F : ℝ → ℝ) (t : ℝ) (e : E) (s : Config X E) :
    train w a F e t t s = tone a F t e * transfer w e (route w a t (t-eps) s) := by
  unfold tone train
  rw [sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have k := (mem_returns _).mp hm
  rw [← hs.input_via t (t-eps),hs.read k.1 (k.2.trans (eps_step _))]
  rfl

variable [Fintype E]

def series (w : Wiring X E) (a x : E → ℝ) (F : ℝ → ℝ) (t : ℝ) (s : Config X E) :=
  ∑ e, x e * train w a F e t t s

theorem series_meas (hs : Spaced w a) (x : E → ℝ) (F : ℝ → ℝ) (t : ℝ) :
    Measurable (series w a x F t) :=
  Finset.measurable_fun_sum _ fun e _ => measurable_const.mul (train_meas hs F e _ _)

variable [Countable X] {T : ℝ}

theorem series_stats (hs : Spaced w a) (ht : 0 < T) (x : E → ℝ) (F : ℝ → ℝ) (t : ℝ) :
    MemLp (series w a x F t) 2 (eqLaw X E T) ∧
    (∫ s, series w a x F t s ∂eqLaw X E T) = 0 ∧
    ms (eqLaw X E T) (series w a x F t) = ∑ e, (x e * tone a F t e)^2 * T^2 := by
  have := prob_eq X E ht
  let y := fun e => x e * tone a F t e
  let U := fun e s => y e * transfer w e s
  let V := fun s => ∑ e, U e s
  have mp := hs.mp ht t (t-eps)
  have eq : series w a x F t = fun s => V (route w a t (t-eps) s) := by
    ext s
    simp only [series,sample hs,V,U,y,mul_assoc]
  have l (e) (_ : e ∈ (univ : Finset E)) : MemLp (U e) 2 (eqLaw X E T) :=
    (transfer_L2 w e ht).const_mul _
  have m : Measurable V := by unfold V U; fun_prop
  rw [eq,ms_push mp m,expect_push mp m]
  refine ⟨(memLp_finsetSum univ l).comp_measurePreserving mp,?_,?_⟩
  · unfold V
    rw [integral_finsetSum _ fun e he => (l e he).integrable (by norm_num)]
    exact sum_eq_zero fun e _ => by unfold U; rw [integral_const_mul,transfer_mean w e ht,mul_zero]
  · have o (e : E) (_ : e ∈ (univ : Finset E)) (f) (_ : f ∈ (univ : Finset E))
        (ne : e ≠ f) : cov (eqLaw X E T) (U e) (U f) = 0 := by
      unfold U
      rw [cov_mul_left,cov_mul_right]
      by_cases he : e ∈ active a (t-eps) (t+eps)
      · by_cases hf : f ∈ active a (t-eps) (t+eps)
        · rw [transfer_other ht (hs.active_matching (eps_step _)) he hf ne,mul_zero,mul_zero]
        · simp [y,tone_off F hf]
      · simp [y,tone_off F he]
    unfold V
    rw [ms_orthogonal univ l o]
    exact sum_congr rfl fun e _ => by unfold U; rw [ms_const_mul,transfer_ms w e ht]

theorem series_bound (hs : Spaced w a) (ht : 0 < T) (x : E → ℝ)
    {F : ℝ → ℝ} {B : ℝ} (hb : ∀ y, |F y| ≤ B) (t : ℝ) :
    ms (eqLaw X E T) (series w a x F t) ≤ (∑ e, x e^2)*B^2*T^2 := by
  rw [(series_stats hs ht x F t).2.2,sum_mul,sum_mul]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((tone_bound hs hb t e).trans (le_abs_self _)))
    (sq_nonneg _)

end PureHeat.Band
