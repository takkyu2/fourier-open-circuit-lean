module

public import Heat.Proportion

/-! Exact fiber norm for any square integrable, centered momentum factor. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {v w : Letter} {f g : ℝ → ℝ}

structure ZeroMean (T : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  lp : MemLp f 2 (Gate.law T)
  zero : (∫ p, f p ∂Gate.law T) = 0

theorem Centered.zeroMean (p : Centered T v) (ht : 0 < T) : ZeroMean T v.eval := by
  have := prob ht
  exact ⟨v.cont.measurable,bounded_lp v.cont.measurable
    ((ae_positive T).mono fun x hx => v.small x hx),p⟩

theorem ZeroMean.sq (p : ZeroMean T f) (ht : 0 < T) (w : Minor M R)
    (a : Idx d) (l : Size d) : Square T (simple R a f l) := by
  let U : Window l := fun i x => R l i x.1 * f (value (loc a l i) x.2)
  have m (i) : Measurable (U i) := ((w.meas l i).comp measurable_fst).mul
    (p.meas.comp ((value_meas _).comp measurable_snd))
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => m i),memLp_finsetSum univ
    (f:=U) (fun i _ => ?_)⟩
  have : IsProbabilityMeasure (law T l) := prob_eq _ _ ht
  have b : MeasurePreserving (fun x : Box l => value (loc a l i) x.2)
      (equilibrium T l) (Gate.law T) := (value_mp ht _).comp measurePreserving_snd
  refine ((p.lp.comp_measurePreserving b).const_mul M).mono (m i).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  simp only [U,Function.comp_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right ((w.size l i x.1).trans (le_abs_self M)) (abs_nonneg _)

theorem ZeroMean.cov (p : ZeroMean T f) (ht : 0 < T)
    {r s : Port (SitesOf l)} (k : s ≠ r) (b c : ℝ) :
    PureHeat.cov (law T l) (fun x => b * f (value r x)) (fun x => c * f (value s x)) = 0 := by
  have g := port_factor ht r p.meas (f:=fun x => f (value s x))
    (p.meas.comp (value_meas s)) (fun x y => congrArg f (single_off k x y))
  rw [p.zero,zero_mul] at g
  unfold PureHeat.cov
  simp_rw [show ∀ x : Gas l, b*f (value r x)*(c*f (value s x)) =
    b*c*(f (value r x)*f (value s x)) by intro;ring]
  rw [integral_const_mul,g,mul_zero]

theorem ZeroMean.fiber_ms (p : ZeroMean T f) (ht : 0 < T)
    (R : Weights d) (a : Idx d) (z : Env l) :
    ms (law T l) (fiber (simple R a f l) z) =
    (∑ i, (R l i z)^2) * ms (Gate.law T) f := by
  let g := fun i (x : Gas l) => R l i z * f (value (loc a l i) x)
  have b (i) (_ : i ∈ univ) : MemLp (g i) 2 (law T l) :=
    (p.lp.comp_measurePreserving (value_mp ht _)).const_mul _
  refine (ms_orthogonal univ b (fun i _ j _ k =>
    p.cov ht (fun e => k (loc_inj a l e.symm)) _ _)).trans ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold g
  rw [ms_const_mul,ms_push (value_mp ht _) p.meas]


theorem ZeroMean.budget (p : ZeroMean T f) (ht : 0 < T) (w : Minor M R)
    (a : Idx d) (l : Size d) :
    sqV T (simple R a f l) ≤ M^2 * ms (Gate.law T) f := by
  apply sqV_uniform ht (p.sq ht w a l)
  intro z
  rw [p.fiber_ms ht R a z,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (ms_pos _ _)
  have e (i) (_ : i ∈ univ) : (R l i z)^2 ≤ M^2 :=
    sq_le_sq.mpr ((w.size _ _ _).trans (le_abs_self _))
  simpa only [sum_const,card_univ,volumeOf,nsmul_eq_mul] using sum_le_sum e

theorem ZeroMean.minus (p : ZeroMean T f) (q : ZeroMean T g) (ht : 0 < T) :
    ZeroMean T (fun x => f x-g x) := by
  have := prob ht
  refine ⟨p.meas.sub q.meas,p.lp.sub q.lp,?_⟩
  rw [integral_sub (p.lp.integrable (by norm_num)) (q.lp.integrable (by norm_num)),
    p.zero,q.zero,sub_zero]

theorem ZeroMean.scale (p : ZeroMean T f) (c : ℝ) : ZeroMean T (fun x => c*f x) := by
  refine ⟨measurable_const.mul p.meas,p.lp.const_mul _,?_⟩
  rw [integral_const_mul,p.zero,mul_zero]

theorem simple_minus (R : Weights d) (a : Idx d) (f g : ℝ → ℝ) :
    simple R a (fun x => f x - g x) = simple R a f - simple R a g := by
  funext l x;simp [simple,mul_sub,sum_sub_distrib]

theorem simple_scale (R : Weights d) (a : Idx d) (f : ℝ → ℝ) (c : ℝ) :
    simple R a (fun x => c*f x) = c • simple R a f := by
  funext l x
  simp only [simple,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

end PureHeat.Charges
