module

public import Heat.LocalLaw

/-! Temperature changes on the one-port and two-port reference marginals. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit Gate Product Classical Function
variable {X E : Type*} {w : Wiring X E} {S : Set E} {U : ℝ}
    {e f : E} {i j : Port X}

    {L N : Finset (Port X)} {F : Port X → Config X E → ℝ}

open ProbabilityTheory
variable {t : ℝ}

def discount (U t x : ℝ) := Real.exp (-beta U t * x)

@[fun_prop] theorem discount_meas (U t : ℝ) : Measurable (discount U t) := by
  unfold discount;fun_prop

theorem cool (hu : 0 < U) (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ x, discount U t x * f x ∂law U) = (t/U)*(∫ x, f x ∂law t) := by
  rw [law_eq,law_eq,integral_withDensity_eq_integral_toReal_smul (pdf_meas _)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (pdf_meas _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity),smul_eq_mul,smul_eq_mul]
    unfold discount beta
    rw [← mul_assoc, mul_assoc U⁻¹,← Real.exp_add,
      show -(U⁻¹*x) + -(1/t - 1/U)*x = -(t⁻¹*x) by ring]
    field_simp
  · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]

theorem cool_norm (hu : 0 < U) (ht : 0 < t) : (∫ x, discount U t x ∂law U) = t/U := by
  have := prob ht
  simpa using cool hu ht (fun _ => 1)

theorem cool_moment (hu : 0 < U) (ht : 0 < t) : (∫ x, discount U t x*x ∂law U) = (t/U)*t := by
  simpa only [law_one ht] using cool hu ht (fun x => x)


def exitPort (w : Wiring X E) (S : Set E) (i : Port X) (z : Config X E) :=
  value i (post w S z)

@[fun_prop] theorem exit_meas (w : Wiring X E) (S : Set E) (i : Port X) :
    Measurable (exitPort w S i) := (value_meas i).comp (post_meas w S)

theorem post_mp [Countable X] [Countable E] (hu : 0 < U) (hm : w.Matching S) :
    MeasurePreserving (post w S) (eqLaw X E U) (eqLaw X E U) :=
  matching_preserving hu hm (gibbs_preserving hu)

variable [Fintype X] [Fintype E]

theorem exit_single (hu : 0 < U) (hm : w.Matching S) (i : Port X) :
    MeasurePreserving (exitPort w S i) (eqLaw X E U) (law U) :=
  (port_eval (fun _ => hu) i.1 i.2).comp (post_mp hu hm)

theorem exit_pair (hu : 0 < U) (hm : w.Matching S) (h : i ≠ j) :
    MeasurePreserving (fun z => (exitPort w S i z,exitPort w S j z))
      (eqLaw X E U) ((law U).prod (law U)) :=
  (two_ports (fun _ => hu) (b:=i.1) (i:=i.2) (c:=j.1) (j:=j.2) h).comp (post_mp hu hm)

theorem pair_integral (hu : 0 < U) (hm : w.Matching S) (h : i ≠ j)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    avg (eqLaw X E U) (fun z => f (exitPort w S i z) * g (exitPort w S j z)) =
      (∫ x, f x ∂law U)*(∫ x, g x ∂law U) := by
  have := prob hu
  exact (expect_push (exit_pair hu hm h) (g:=fun z => f z.1 * g z.2) (by fun_prop)).trans
    (integral_prod_mul f g)

omit [Fintype X] [Fintype E] in
theorem at_pair (h : Blend w S F) (he : e ∈ S) (U t : ℝ) (z : Config X E) :
    portion U (fun _ => t) F (dual w e) z =
      discount U t (exitPort w S (A w e) z) * discount U t (exitPort w S (B w e) z) := by
  unfold portion dual discount exitPort
  rw [prod_insert (by simpa using ab w e),prod_singleton,← Real.exp_add,← Real.exp_add,
    ← mul_add,← mul_add,h.total e he,post_total h.matchS he]


omit [Fintype X] [Fintype E] in
theorem at_lone (h : Blend w S F) (hi : idle w S i) (U t : ℝ) (z : Config X E) :
    portion U (fun _ => t) F {i} z = discount U t (exitPort w S i z) := by
  simp only [portion,prod_singleton,discount,exitPort,(h.lone hi z).1,(h.lone hi z).2]

theorem mass_equal (h : Blend w S F) (b : Block w S L) (hu : 0 < U) (ht : 0 < t) :
    avg (eqLaw X E U) (portion U (fun _ => t) F L) = (t/U)^L.card := by
  cases b with
  | @one i p =>
    simp only [avg,at_lone h p,card_singleton,pow_one]
    exact (expect_push (exit_single hu h.matchS i) (discount_meas U t)).trans (cool_norm hu ht)
  | @two e he =>
    rw [show portion U (fun _ => t) F (dual w e) = _ from funext (at_pair h he U t)]
    rw [pair_integral hu h.matchS (ab w e) (discount_meas U t) (discount_meas U t),
      cool_norm hu ht]
    simp [dual,ab,sq]

theorem first_equal (h : Blend w S F) (b : Block w S L) (hi : i ∈ L)
    (hu : 0 < U) (ht : 0 < t) :
    avg (eqLaw X E U) (fun z => portion U (fun _ => t) F L z * exitPort w S i z) =
      avg (eqLaw X E U) (portion U (fun _ => t) F L) * t := by
  rw [mass_equal h b hu ht]
  have l : Measurable (fun x => discount U t x * x) := by fun_prop
  cases b with
  | @one j p =>
    rw [mem_singleton] at hi
    subst i
    simp only [avg,at_lone h p,card_singleton,pow_one]
    exact (expect_push (exit_single hu h.matchS j) l).trans (cool_moment hu ht)
  | @two e he =>
    simp only [at_pair h he]
    simp [dual,ab] at hi ⊢
    rcases hi with rfl|rfl
    · simp only [fun z => mul_right_comm (discount U t (exitPort w S (A w e) z))
        (discount U t (exitPort w S (B w e) z)) (exitPort w S (A w e) z)]
      rw [pair_integral hu h.matchS (ab w e) l (discount_meas U t),
        cool_norm hu ht,cool_moment hu ht]
      ring
    · simp_rw [mul_assoc]
      rw [pair_integral hu h.matchS (ab w e) (discount_meas U t) l,
        cool_norm hu ht,cool_moment hu ht]
      ring

end PureHeat.Gibbs
