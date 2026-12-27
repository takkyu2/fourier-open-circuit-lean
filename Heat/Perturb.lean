module

public import Heat.LocalBounds

/-! Comparing a true two-temperature block to the equal-temperature block. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit Gate Product Classical Function
variable {X E : Type*} {w : Wiring X E} {S : Set E} {U : ℝ}
    {e f : E} {i j : Port X}

    {L N : Finset (Port X)} {F : Port X → Config X E → ℝ}

variable {m D : ℝ} {T : X → ℝ}

theorem total_match (h : Blend w S F) (b : Block w S L) (z : Config X E) :
    ∑ i ∈ L, F i z = totalExit w S L z := by
  unfold totalExit exitPort
  cases b with
  | one p => simp [(h.lone p z).1,(h.lone p z).2]
  | @two e he =>
    rw [dual,sum_insert (by simpa using ab w e),sum_singleton,sum_insert (by simpa using ab w e),
      sum_singleton,h.total e he,post_total h.matchS he]

theorem portion_change (h : Blend w S F) (g : Range T m U) (b : Block w S L)
    (i : Port X) (hd : ∀ j ∈ L, |beta U (T j.2) - beta U (T i.2)| ≤ D)
    {z : Config X E} (hz : safe z) :
    |portion U T F L z - portion U (fun _ => T i.2) F L z| ≤ D*totalExit w S L z := by
  have r (j : Port X) := h.positive hz j
  have n : ∀ P : X → ℝ, (∀ x, 0 ≤ beta U (P x)) →
      ∑ j ∈ L, -(beta U (P j.2))*F j z ≤ 0 :=
    fun _ k => sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (k _)) (r j).le
  unfold portion
  rw [← Real.exp_sum,← Real.exp_sum]
  have e (s t : ℝ) (a : s ≤ 0) (b : t ≤ 0) : |Real.exp s - Real.exp t| ≤ |s-t| := by
    have l (s t : ℝ) (a : s ≤ 0) (g : t ≤ s) : |Real.exp s-Real.exp t| ≤ |s-t| := by
      have k := Lattice.exp_dev le_rfl (sub_nonpos.mpr g)
      rw [Real.exp_zero,one_mul,abs_sub_comm t] at k
      rw [show Real.exp s-Real.exp t = Real.exp s*(1-Real.exp (t-s)) by
        rw [mul_sub,mul_one,← Real.exp_add,add_sub_cancel],abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr a)).trans k
    rcases le_total t s with g|g
    · exact l s t a g
    · rw [abs_sub_comm,abs_sub_comm s];exact l t s b g
  refine (e _ _ (n T g.beta_nonneg) (n (fun _ => T i.2) (fun _ => g.beta_nonneg _))).trans ?_
  rw [← sum_sub_distrib,← total_match h b,mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [← sub_mul,abs_mul,abs_of_pos (r j),neg_sub_neg,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hd j hj) (r j).le

variable [Fintype X] [Fintype E]

theorem exit_deviation (h : Blend w S F) (g : Range T m U) (i : Port X) :
    ms (eqLaw X E U) (fun z => exitPort w S i z - T i.2) ≤ 6*U^2 := by
  have := prob_eq X E g.upper
  have p : ms (eqLaw X E U) (fun _ => T i.2) = (T i.2)^2 := by simp [ms]
  apply (ms_sub_bound (exit_L2 h.matchS g.upper i) (memLp_const _)).trans
  rw [p,exit_ms h.matchS g.upper]
  nlinarith [pow_le_pow_left₀ (g.pos i.2).le (g.high i.2) 2]


theorem perturbation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w u S F : Ω → ℝ} (a : Weight μ w) (b : Weight μ u) (p : MemLp S 2 μ)
    (q : MemLp F 2 μ) (hd : 0 ≤ D) (e : ∀ᵐ z ∂μ, |w z-u z| ≤ D*S z)
    (c : ℝ) (hc : avg μ (fun z => u z*F z) = avg μ u*c) :
    |avg (tilt μ w) F - c| ≤
      (D/2 * (ms μ S + ms μ (fun z => F z-c)))/avg μ w := by
  have l : MemLp (fun z => F z-c) 2 μ := q.sub (memLp_const _)
  have v (w : Ω → ℝ) (hw : Weight μ w) :
      (∫ z, w z*(F z-c) ∂μ) = avg μ (fun z => w z*F z) - avg μ w*c := by
    simp_rw [mul_sub]
    rw [integral_sub (hw.dom (int_of_lp q)) (hw.int.mul_const _),integral_mul_const]
    rfl
  have g : (∫ z, (w z-u z)*(F z-c) ∂μ) =
      avg μ (fun z => w z*F z) - avg μ w*c := by
    simp_rw [sub_mul]
    rw [integral_sub (a.dom (int_of_lp l)) (b.dom (int_of_lp l)),v w a,v u b,hc,sub_self,sub_zero]
  rw [a.expect,show avg μ (fun z => w z*F z)/avg μ w - c =
      (avg μ (fun z => w z*F z) - avg μ w*c)/avg μ w from by
        have := a.mass;field_simp,← g,abs_div,abs_of_pos a.mass,← Real.norm_eq_abs]
  have j := p.integrable_sq.add l.integrable_sq
  apply div_le_div_of_nonneg_right _ a.mass.le
  unfold ms
  rw [← integral_add p.integrable_sq l.integrable_sq,← integral_const_mul]
  apply norm_integral_le_of_norm_le (j.const_mul _)
  filter_upwards [e] with z hz
  simp only [Real.norm_eq_abs,abs_mul,Pi.add_apply]
  apply (mul_le_mul_of_nonneg_right hz (abs_nonneg (F z-c))).trans
  have k := mul_le_mul_of_nonneg_left (sq_nonneg (S z-|F z-c|)) hd
  rw [sub_sq,sq_abs] at k
  linarith

theorem exit_mean (h : Blend w S F) (g : Range T m U) (b : Block w S L) (hi : i ∈ L)
    (hd : ∀ j ∈ L, |beta U (T j.2) - beta U (T i.2)| ≤ D) :
    |mean (localLaw U T F) (post w S) i - T i.2| ≤ (7*U^2/lower m U)*D := by
  have := prob_eq X E g.upper
  have dn : 0 ≤ D := (abs_nonneg _).trans (hd i hi)
  have a := weight_of h g L
  have r : Range (fun _ : X => T i.2) m U :=
    ⟨g.positive,g.ordered,fun _ => g.low i.2,fun _ => g.high i.2⟩
  have p := perturbation a (weight_of h r L) (total_L2 h.matchS g.upper L)
    (exit_L2 h.matchS g.upper i) dn
    ((ae_safe (T:=fun _ : X => U) (E:=E) (fun _ => g.upper)).mono fun _ hz =>
      portion_change h g b i hd hz) (T i.2) (first_equal h b hi g.upper (g.pos i.2))
  unfold mean
  rw [local_mean h g b hi (fun z => z) measurable_id]
  refine p.trans ?_
  have l := add_le_add (total_ms h.matchS b g.upper) (exit_deviation h g i)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (by positivity : 0 ≤ D/2)) a.mass.le)
  exact (div_le_div_of_nonneg_left (by positivity) (lower_pos g)
    (mass_bound h b g)).trans_eq (by ring)

end PureHeat.Gibbs
