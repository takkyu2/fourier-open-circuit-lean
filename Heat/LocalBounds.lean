module

public import Heat.Cool

/-! Uniform normalization and second moments for the initial independent blocks. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit Gate Product Classical Function
variable {X E : Type*} {w : Wiring X E} {S : Set E} {U : ℝ}
    {e f : E} {i j : Port X}

    {L N : Finset (Port X)} {F : Port X → Config X E → ℝ}

variable {m : ℝ} {T : X → ℝ} [Fintype X] [Fintype E]

def lower (m U : ℝ) := (m/U)^2

omit [Fintype X] in
theorem lower_pos (g : Range T m U) : 0 < lower m U := by
  have := g.positive;have := g.upper
  unfold lower; positivity

theorem mass_bound (h : Blend w S F) (b : Block w S L) (g : Range T m U) :
    lower m U ≤ avg (eqLaw X E U) (portion U T F L) := by
  have := prob_eq X E g.upper
  have r : Range (fun _ : X => m) m U := ⟨g.positive,g.ordered,fun _ => le_rfl,fun _ => g.ordered⟩
  have l : lower m U ≤ (m/U)^L.card :=
    pow_le_pow_of_le_one (div_nonneg g.positive.le g.upper.le)
      ((div_le_one g.upper).mpr g.ordered) b.small
  rw [← mass_equal h b g.upper g.positive] at l
  refine l.trans (integral_mono_ae (weight_of h r _).int (weight_of h g _).int ?_)
  filter_upwards [ae_safe (T:=fun _ : X => U) (E:=E) (fun _ => g.upper)] with z hz
  unfold portion
  rw [← Real.exp_sum,← Real.exp_sum,Real.exp_le_exp]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (h.positive hz j).le
  exact neg_le_neg (sub_le_sub (one_div_le_one_div_of_le g.positive (g.low _)) le_rfl)

theorem exit_L2 (hm : w.Matching S) (hu : 0 < U) (i : Port X) :
    MemLp (exitPort w S i) 2 (eqLaw X E U) :=
  (port_L2 (fun _ => hu) i.1 i.2).comp_measurePreserving (post_mp hu hm)

theorem exit_ms (hm : w.Matching S) (hu : 0 < U) (i : Port X) :
    ms (eqLaw X E U) (exitPort w S i) = 2*U^2 :=
  (expect_push (exit_single hu hm i) (g:=fun x => x^2) (by fun_prop)).trans (law_two hu)

theorem local_L2 (h : Blend w S F) (g : Range T m U) (i : Port X) :
    MemLp (exitPort w S i) 2 (localLaw U T F) := by
  have := prob_eq X E g.upper
  exact (weight_of h g _).lp (exit_meas ..) (exit_L2 h.matchS g.upper i)

def second (m U : ℝ) := 2*U^2/lower m U

theorem local_second (h : Blend w S F) (g : Range T m U) (i : Port X) :
    ms (localLaw U T F) (exitPort w S i) ≤ second m U := by
  have := prob_eq X E g.upper
  obtain ⟨L,b,hi⟩ := blocks w S i
  have a := weight_of h g L
  have l := (exit_L2 h.matchS g.upper i).integrable_sq
  have e := local_mean h g b hi (fun x => x^2) (by fun_prop)
  change avg (localLaw U T F) (fun z => (exitPort w S i z)^2) ≤ _
  unfold exitPort
  rw [e,a.expect]
  apply le_trans (div_le_div_of_nonneg_right _ a.mass.le)
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*U^2) (lower_pos g) (mass_bound h b g))
  rw [← exit_ms h.matchS g.upper i]
  exact integral_mono_ae (a.dom l) l (a.bound.mono fun z hz => mul_le_of_le_one_left (sq_nonneg _) hz)

def totalExit (w : Wiring X E) (S : Set E) (L : Finset (Port X)) (z : Config X E) :=
  ∑ i ∈ L, exitPort w S i z

theorem total_L2 (hm : w.Matching S) (hu : 0 < U) (L : Finset (Port X)) :
    MemLp (totalExit w S L) 2 (eqLaw X E U) :=
  memLp_finsetSum L fun i _ => exit_L2 hm hu i

theorem total_ms (hm : w.Matching S) (b : Block w S L) (hu : 0 < U) :
    ms (eqLaw X E U) (totalExit w S L) ≤ 8*U^2 := by
  unfold totalExit
  cases b with
  | @one i =>
    simp only [sum_singleton]
    exact (exit_ms hm hu i).trans_le (by nlinarith [sq_nonneg U])
  | @two e =>
    simp only [dual,sum_insert (by simpa using ab w e : A w e ∉ ({B w e} : Finset _)),
      sum_singleton]
    have f := exit_L2 hm hu (A w e)
    have k := exit_L2 hm hu (B w e)
    apply (ms_add_bound f k).trans
    rw [exit_ms hm hu,exit_ms hm hu]
    linarith

end PureHeat.Gibbs
