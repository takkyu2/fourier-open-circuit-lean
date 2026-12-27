module

public import Heat.Launch

/-! The cut immediately before the initial matching, under the same physical law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit Gate Product Classical Function
variable {X E : Type*} {w : Wiring X E} {S : Set E} {U : ℝ}
    {e f : E} {i j : Port X}

    {L N : Finset (Port X)} {F : Port X → Config X E → ℝ}

variable {m t D : ℝ} {T : X → ℝ} [Fintype X] [Fintype E]

theorem pre_equal (h : Blend w S F) (b : Block w S L) (hi : i ∈ L)
    (hu : 0 < U) (ht : 0 < t) :
    avg (eqLaw X E U) (fun z => portion U (fun _ => t) F L z * value i z) =
      avg (eqLaw X E U) (portion U (fun _ => t) F L) * t := by
  let G (z : Config X E) := Real.exp (-(beta U t) * ∑ j ∈ L, value j z) * value i z
  have eq (z : Config X E) :
      portion U (fun _ => t) F L z = Real.exp (-(beta U t) * ∑ j ∈ L, value j z) ∧
      portion U (fun _ => t) F L z = Real.exp (-(beta U t) * ∑ j ∈ L, value j (post w S z)) := by
    unfold portion
    rw [← Real.exp_sum,← Finset.mul_sum]
    have a := total_match h b z
    unfold totalExit exitPort at a
    refine ⟨?_,by rw [a]⟩
    cases b with
    | one p => simp [(h.lone p z).1]
    | @two e he =>
      simp only [dual,sum_insert (by simpa using ab w e : A w e ∉ ({B w e} : Finset _)),
        sum_singleton,h.total e he]
  rw [← first_equal h b hi hu ht]
  conv => lhs; arg 2; ext z; rw [(eq z).1]
  conv => rhs; arg 2; ext z; rw [(eq z).2]
  exact (expect_push (post_mp hu h.matchS) (g:=G) (by unfold G; fun_prop)).symm

theorem local_pre (h : Blend w S F) (g : Range T m U) (b : Block w S L) (hi : i ∈ L)
    (f : ℝ → ℝ) (hf : Measurable f) :
    avg (localLaw U T F) (fun z => f (value i z)) =
      avg (tilt (eqLaw X E U) (portion U T F L)) (fun z => f (value i z)) := by
  have := prob_eq X E g.upper
  obtain ⟨J,hJ,hp⟩ := b.copies h.matchS g.upper
  exact (factorization h g hJ hp).mean (by fun_prop) (fun x y => by rw [hJ.preIn i hi])

theorem pre_L2 (h : Blend w S F) (g : Range T m U) (i : Port X) :
    MemLp (value i) 2 (localLaw U T F) := by
  have := prob_eq X E g.upper
  exact (weight_of h g _).lp (value_meas _) (port_L2 (fun _ => g.upper) i.1 i.2)

theorem pre_second (h : Blend w S F) (g : Range T m U) (i : Port X) :
    ms (localLaw U T F) (value i) ≤ second m U := by
  have := prob_eq X E g.upper
  obtain ⟨L,b,hi⟩ := blocks w S i
  have a := weight_of h g L
  have l : Integrable (fun z => (value i z)^2) (eqLaw X E U) :=
    (port_L2 (fun _ => g.upper) i.1 i.2).integrable_sq
  change avg (localLaw U T F) (fun z => (value i z)^2) ≤ _
  rw [local_pre h g b hi (fun x => x^2) (by fun_prop),a.expect]
  apply le_trans (div_le_div_of_nonneg_right _ a.mass.le)
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*U^2) (lower_pos g) (mass_bound h b g))
  rw [← port_ms (E:=E) (t:=fun _ : X => U) (fun _ => g.upper) i.1 i.2]
  exact integral_mono_ae (a.dom l) l (a.bound.mono fun z hz => mul_le_of_le_one_left (sq_nonneg _) hz)


theorem pre_rows (h : Blend w S F) (g : Range T m U) (i : Port X) :
    ∑ j, |cc (localLaw U T F) (value i) (value j)| ≤ 2*second m U := by
  have := local_prob h g
  have := prob_eq X E g.upper
  obtain ⟨L,b,hi⟩ := blocks w S i
  obtain ⟨J,hJ,hp⟩ := b.copies h.matchS g.upper
  have a := pre_L2 h g
  have v := pre_second h g
  rw [← sum_subset (subset_univ L) (fun j _ hj => by
    rw [cc_eq (a i) (a j)]
    have f := (factorization h g hJ hp).cov (value_meas i) (value_meas j)
      (hJ.preIn i hi) (hJ.preOut j hj)
    exact (congrArg abs (sub_eq_zero.mpr f)).trans abs_zero)]
  refine (sum_le_sum (fun j _ => cc_abs (a i) (a j) (v i) (v j))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b.small) (second_nonneg g)

theorem pre_var (h : Blend w S F) (g : Range T m U) (c : Coeff X) :
    var (localLaw U T F) (point c) ≤ budget m U * size c := by
  have := local_prob h g
  refine (linear_variance c (pre_L2 h g) (pre_rows h g)).trans ?_
  unfold budget size
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sum_nonneg fun _ _ =>
    sq_nonneg _)

theorem pre_mean (h : Blend w S F) (g : Range T m U) (b : Block w S L) (hi : i ∈ L)
    (hd : ∀ j ∈ L, |beta U (T j.2) - beta U (T i.2)| ≤ D) :
    |avg (localLaw U T F) (value i) - T i.2| ≤ (7*U^2/lower m U)*D := by
  have := prob_eq X E g.upper
  have dn : 0 ≤ D := (abs_nonneg _).trans (hd i hi)
  have a := weight_of h g L
  have r : Range (fun _ : X => T i.2) m U :=
    ⟨g.positive,g.ordered,fun _ => g.low i.2,fun _ => g.high i.2⟩
  have l₂ : MemLp (value i) 2 (eqLaw X E U) := port_L2 (fun _ => g.upper) i.1 i.2
  have a₂ : ms (eqLaw X E U) (fun z => value i z - T i.2) ≤ 6*U^2 := by
    have e : ms (eqLaw X E U) (fun _ => T i.2) = (T i.2)^2 := by simp [ms]
    apply (ms_sub_bound l₂ (memLp_const _)).trans
    rw [e,show ms (eqLaw X E U) (value i) = 2*U^2 from port_ms (fun _ => g.upper) i.1 i.2]
    nlinarith [pow_le_pow_left₀ (g.pos i.2).le (g.high i.2) 2]
  have p := perturbation a (weight_of h r L) (total_L2 h.matchS g.upper L)
    l₂ dn
    ((ae_safe (T:=fun _ : X => U) (E:=E) (fun _ => g.upper)).mono fun _ hz =>
      portion_change h g b i hd hz) (T i.2) (pre_equal h b hi g.upper (g.pos i.2))
  rw [local_pre h g b hi (fun z => z) measurable_id]
  refine p.trans ?_
  have l := add_le_add (total_ms h.matchS b g.upper) a₂
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (by positivity : 0 ≤ D/2)) a.mass.le)
  exact (div_le_div_of_nonneg_left (by positivity) (lower_pos g)
    (mass_bound h b g)).trans_eq (by ring)


end PureHeat.Gibbs
