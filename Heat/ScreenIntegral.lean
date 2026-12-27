module

public import Heat.ScreenDensity
public import Heat.Resample

/-! A vanishing Laplace transform annihilates all continuous functions on the cube. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

variable [Countable X] [Countable E]

omit [Countable E] in
theorem screen_lp (ht : 0 < T) (G : C(Screen X,ℝ)) :
    MemLp (fun x => G (encode x)) 2 (eqLaw X E T) := by
  have := prob_eq X E ht
  exact MemLp.of_bound (G.continuous.measurable.comp encode_meas).aestronglyMeasurable ‖G‖
    (ae_of_all _ fun _ => G.norm_coe_le_norm _)

theorem Null.poly (h : Null T F) (ht : 0 < T) (i : MemLp F 2 (eqLaw X E T))
    {G : C(Screen X,ℝ)} (m : G ∈ spanScreen X) :
    cov (eqLaw X E T) F (fun x => G (encode x)) = 0 := by
  unfold spanScreen at m
  induction m using Submodule.span_induction with
  | mem G u =>
    obtain ⟨J,r,v,p⟩ := u
    refine Eq.trans ?_ (h J r v)
    exact integral_congr_ae ((ae_safe (fun _ => ht)).mono fun x hx =>
      congrArg (F x * ·) (p x hx))
  | zero => simp [cov]
  | add G H _ _ a b =>
    simp only [ContinuousMap.add_apply,cov_add_right i (screen_lp ht G) (screen_lp ht H),a,b,add_zero]
  | smul s G _ a =>
    simp only [ContinuousMap.smul_apply,smul_eq_mul,cov_mul_right,a,mul_zero]

theorem Null.cont (h : Null T F) (ht : 0 < T) (i : MemLp F 2 (eqLaw X E T))
    (G : C(Screen X,ℝ)) : cov (eqLaw X E T) F (fun x => G (encode x)) = 0 := by
  have := prob_eq X E ht
  by_contra d
  let c := cov (eqLaw X E T) F (fun x => G (encode x))
  obtain ⟨ε,p,q⟩ := exists_between (show 0 < |c|/(ms (eqLaw X E T) F + 1) from
    div_pos (abs_pos.mpr d) (by linarith [ms_pos (eqLaw X E T) F]))
  obtain ⟨P,r,s⟩ := uniform_screens G p
  have a := cov_sq i ((screen_lp ht G).sub (screen_lp ht P))
  have u := ms_pos (eqLaw X E T) F
  have v := bounded_ms (μ:=eqLaw X E T)
    (f:=fun x => G (encode x)-P (encode x)) (ae_of_all _ fun x => s _)
  have l := a.trans (mul_le_mul_of_nonneg_left v u)
  erw [cov_sub_right i (screen_lp ht G) (screen_lp ht P),
    h.poly ht i r,sub_zero] at l
  change c^2 ≤ _ at l
  have k := (lt_div_iff₀ (by linarith : 0 < ms (eqLaw X E T) F + 1)).mp q
  have b := pow_lt_pow_left₀ k (by positivity) (show 2 ≠ 0 by decide)
  rw [sq_abs] at b
  nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (ms (eqLaw X E T) F)),
    mul_nonneg u (sq_nonneg ε)]

end PureHeat.Ergodic
