module

public import Heat.Blocks

/-! The physical Gibbs tilt relative to the upper reference temperature. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs

open Stats Circuit Gate Product Classical Function
variable {X E : Type*} {w : Wiring X E} {S : Set E} {U : ℝ}
    {e f : E} {i j : Port X}

    {L N : Finset (Port X)} {F : Port X → Config X E → ℝ}

variable {m : ℝ} {T : X → ℝ}

theorem Range.pos (h : Range T m U) (i : X) : 0 < T i := h.positive.trans_le (h.low i)
theorem Range.upper (h : Range T m U) : 0 < U := h.positive.trans_le h.ordered

theorem Range.beta_nonneg (h : Range T m U) (i : X) : 0 ≤ beta U (T i) :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (h.pos i) (h.high i))

theorem Range.beta_dist (h : Range T m U) (i j : X) :
    |beta U (T i) - beta U (T j)| ≤ |T i-T j|/m^2 := by
  have a := h.pos i
  have b := h.pos j
  have l := h.positive
  rw [beta,beta,sub_sub_sub_cancel_right,show 1/T i - 1/T j = (T j-T i)/(T i*T j) by field_simp,
    abs_div,abs_of_pos (mul_pos a b),abs_sub_comm (T j)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    ((sq m).trans_le (mul_le_mul (h.low i) (h.low j) l.le a.le))

def portion (U : ℝ) (T : X → ℝ) (F : Port X → Config X E → ℝ) (L : Finset (Port X))
    (z : Config X E) := ∏ i ∈ L, Real.exp (-(beta U (T i.2))*F i z)

theorem weight_of (h : Blend w S F) (g : Range T m U)
    [Countable E] [Countable X] (L : Finset (Port X)) :
    Weight (eqLaw X E U) (portion U T F L) := by
  constructor
  · unfold portion
    exact Finset.measurable_fun_prod _ fun i _ => (measurable_const.mul (h.meas i)).exp
  · exact fun z => prod_pos fun _ _ => Real.exp_pos _
  · filter_upwards [ae_safe (X:=X) (E:=E) (T:=fun _ => U) (fun _ => g.upper)] with z hz
    unfold portion
    rw [← Real.exp_sum,Real.exp_le_one_iff]
    exact sum_nonpos fun i _ => (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (g.beta_nonneg _)) (h.positive hz _).le)

variable [Fintype X] [Fintype E]

def localLaw (U : ℝ) (T : X → ℝ) (F : Port X → Config X E → ℝ) :=
  tilt (eqLaw X E U) (portion U T F univ)

theorem local_prob (h : Blend w S F) (g : Range T m U) : IsProbabilityMeasure (localLaw U T F) := by
  have := prob_eq X E g.upper
  exact (weight_of h g _).prob

theorem factorization (h : Blend w S F) (g : Range T m U)
    {J : Config X E × Config X E → Config X E} (hc : Copies w S L J)
    (hp : MeasurePreserving J ((eqLaw X E U).prod (eqLaw X E U)) (eqLaw X E U)) :
    Split (eqLaw X E U) (portion U T F univ) (portion U T F L) (portion U T F (univ \ L)) J := by
  refine ⟨hp,weight_of h g _,weight_of h g _,weight_of h g _,?_⟩
  intro x y
  unfold portion
  conv => lhs; rw [← prod_sdiff (subset_univ L),mul_comm]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    obtain ⟨r,_,e⟩ := h.shape i
    rw [e,e,hc.preIn i hi,hc.postIn i hi]
  · refine prod_congr rfl fun i hi => ?_
    obtain ⟨r,_,e⟩ := h.shape i
    have z := (mem_sdiff.mp hi).2
    rw [e,e,hc.preOut i z,hc.postOut i z]

theorem local_mean (h : Blend w S F) (g : Range T m U) (b : Block w S L) (hi : i ∈ L)
    (f : ℝ → ℝ) (hf : Measurable f) :
    avg (localLaw U T F) (fun z => f (value i (post w S z))) =
      avg (tilt (eqLaw X E U) (portion U T F L)) (fun z => f (value i (post w S z))) := by
  have := prob_eq X E g.upper
  obtain ⟨J,hJ,hp⟩ := b.copies h.matchS g.upper
  exact (factorization h g hJ hp).mean (by fun_prop) (fun x y => by rw [hJ.postIn i hi])

theorem local_cross (h : Blend w S F) (g : Range T m U) (b : Block w S L) (hi : i ∈ L)
    (hj : j ∉ L) :
    cov (localLaw U T F) (fun z => value i (post w S z)) (fun z => value j (post w S z)) =
      mean (localLaw U T F) (post w S) i * mean (localLaw U T F) (post w S) j := by
  have := prob_eq X E g.upper
  obtain ⟨J,hJ,hp⟩ := b.copies h.matchS g.upper
  exact (factorization h g hJ hp).cov (by fun_prop) (by fun_prop)
    (hJ.postIn i hi) (hJ.postOut j hj)

end PureHeat.Gibbs
