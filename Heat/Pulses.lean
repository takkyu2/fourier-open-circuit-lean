module

public import Heat.Band
public import Heat.Balance

/-! The measured current is a continuous function of time. Its integral includes both end bands. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Band

open Clock Circuit Classical
variable {X E : Type*} {w : Wiring X E} {a : E → ℝ} {t u r v : ℝ} {e : E}

/- `Band.train` is defined in Heat.Specification.
Sampling several returns from a fixed initial section at time t. -/

theorem train_via (hs : Spaced w a) (f : ℝ → ℝ) (e : E) (t u v : ℝ) (s : Config X E) :
    train w a f e u v (route w a t u s) = train w a f e t v s := by
  simp only [train,hs.input_via]

def Supported (f : ℝ → ℝ) := ∀ {x}, x ≤ -eps ∨ eps ≤ x → f x = 0

theorem train_wide {f : ℝ → ℝ} (hf : Supported f) (w : Wiring X E) (a : E → ℝ)
    (e : E) (t : ℝ) (h : r ≤ u) (k : u ≤ v) (s : Config X E) :
    train w a f e t u s =
    ∑ m ∈ returns a e (r-eps) (v+eps), f (u - (a e + m)) * delta (input w a t e m s) := by
  unfold train
  refine sum_subset ?_ ?_
  · intro m hm
    rw [mem_returns,Set.mem_Ioc] at hm ⊢
    constructor <;> linarith
  · intro m _ hm
    rw [mem_returns,Set.mem_Ioc] at hm
    rw [hf (by by_cases q : u - eps < a e + m
               · exact .inl (by linarith [lt_of_not_ge (fun b => hm ⟨q,b⟩)])
               · exact .inr (by linarith)),zero_mul]

theorem train_cont {f : ℝ → ℝ} (hf : Supported f) (hc : Continuous f) (w : Wiring X E)
    (a : E → ℝ) (e : E) (t : ℝ) (s : Config X E) : Continuous (fun v => train w a f e t v s) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have h : Continuous (fun u => ∑ m ∈ returns a e (v-1-eps) (v+1+eps),
      f (u - (a e + m)) * delta (input w a t e m s)) := by fun_prop
  refine h.continuousAt.congr ?_
  filter_upwards [Icc_mem_nhds (show v-1 < v by linarith) (show v < v+1 by linarith)] with u hu
  exact (train_wide hf w a e t hu.1 hu.2 s).symm

theorem train_meas (hs : Spaced w a) (f : ℝ → ℝ) (e : E) (t u : ℝ) :
    Measurable (train w a f e t u) := by
  unfold train input route
  refine Finset.measurable_fun_sum _ fun m _ => measurable_const.mul ?_
  exact delta_meas.comp ((w.measurable_get e).comp (hs.meas _ _))

theorem current_cont (hs : Spaced w a) (e : E) (t : ℝ) (s : Config X E) :
    Continuous (fun r => current w a e r (route w a t r s)) := by
  simp only [current,train_via hs]
  exact train_cont g_off g_cont w a e t s

theorem smooth_integral (w : Wiring X E) (a : E → ℝ) (e : E) (t : ℝ)
    (h : r ≤ u) (s : Config X E) :
    (∫ v in r..u, train w a g e t v s) =
    ∑ m ∈ returns a e (r-eps) (u+eps),
      (G (u-(a e + m)) - G (r-(a e + m))) * delta (input w a t e m s) := by
  let F := fun m v => g (v - (a e + (m:ℤ))) * delta (input w a t e m s)
  have cont (m : ℤ) : Continuous (F m) := by unfold F; fun_prop
  have eq : Set.EqOn (fun v => train w a g e t v s)
      (fun v => ∑ m ∈ returns a e (r-eps) (u+eps), F m v) (Set.uIcc r u) := by
    rw [Set.uIcc_of_le h]
    exact fun v hv => train_wide g_off w a e t hv.1 hv.2 s
  rw [intervalIntegral.integral_congr eq,
    intervalIntegral.integral_finsetSum (f := F) (fun m _ => (cont m).intervalIntegrable _ _)]
  refine sum_congr rfl fun m _ => ?_
  unfold F
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_sub_right,integral_g]

theorem integral_edge (hs : Spaced w a) (e : E) (h : t ≤ u) (s : Config X E) :
    (∫ v in t..u, current w a e v (route w a t v s)) =
    onWire w a (fun _ => delta) t u e s +
      (partialFlow w a e u (route w a t u s) - partialFlow w a e t s) := by
  simp only [current,partialFlow,train_via hs]
  rw [smooth_integral w a e t h s,train_wide dG_off w a e t h le_rfl s,
    train_wide dG_off w a e t le_rfl h s,← sum_sub_distrib,← sub_eq_iff_eq_add,← sum_sub_distrib]
  let S := returns a e (t-eps) (u+eps)
  have sub : returns a e t u ⊆ S := by
    intro m hm
    unfold S
    rw [mem_returns,Set.mem_Ioc] at hm ⊢
    constructor <;> linarith [eps_pos]
  unfold onWire
  have eq : returns a e t u = S.filter (fun m => m ∈ returns a e t u) :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr sub) |>.symm
  rw [eq,sum_filter]
  refine sum_congr rfl fun m _ => ?_
  have p := mem_returns (a := a) (e := e) (t := t) (u := u) m
  simp only [p,Set.mem_Ioc,dG]
  split_ifs <;> first | ring1 | (exfalso; grind)

variable [Fintype E]

def endpoint (w : Wiring X E) (a x : E → ℝ) (t : ℝ) (s : Config X E) : ℝ :=
  ∑ e, x e * partialFlow w a e t s

def measured (w : Wiring X E) (a x : E → ℝ) (t u : ℝ) (s : Config X E) :=
  ∫ v in t..u, flux w a x v (route w a t v s)

theorem flux_cont (hs : Spaced w a) (x : E → ℝ) (t : ℝ) (s : Config X E) :
    Continuous (fun v => flux w a x v (route w a t v s)) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul (current_cont hs e t s)

theorem measured_exact (hs : Spaced w a) (x : E → ℝ) (h : t ≤ u) (s : Config X E) :
    measured w a x t u s = impulse w a x t u s +
      (endpoint w a x u (route w a t u s) - endpoint w a x t s) := by
  unfold measured flux endpoint impulse Clock.total
  rw [intervalIntegral.integral_finsetSum (f := fun e v => x e * current w a e v (route w a t v s))
      (fun e _ => (continuous_const.mul (current_cont hs e t s)).intervalIntegrable _ _),
    ← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [intervalIntegral.integral_const_mul,integral_edge hs e h,mul_add,mul_sub]
  simp only [onWire,mul_sum]

end PureHeat.Band
