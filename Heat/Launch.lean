module

public import Heat.StartBounds

/-! The fresh tape survives the physical tilt with a uniform initial covariance budget. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit Gate Product Classical Function
variable {X E : Type*} {w : Wiring X E} {S : Set E} {U : ℝ}
    {e f : E} {i j : Port X}

    {L N : Finset (Port X)} {F : Port X → Config X E → ℝ}

variable {m : ℝ} {T : X → ℝ} [Fintype X] [Fintype E]

omit [Fintype X] [Fintype E] in
theorem Blend.factor (h : Blend w S F) :
    ∃ Y : Port X → Field X × Field X → ℝ, (∀ i, Measurable (Y i)) ∧
      ∀ i z, F i z = Y i ((post w S z).1,z.1) := by
  choose r _ a using h.shape
  exact ⟨fun i p => (1-r i)*pick p.2 i + r i * pick p.1 i,fun i => by fun_prop,a⟩

theorem track (hm : w.Matching S) (hu : 0 < U) :
    Past (eqLaw X E U) (post w S) Prod.fst := by
  have := prob_eq X E hu
  have aux (s : Config X E → Config X E) (p : Past (eqLaw X E U) s Prod.fst)
      (N : Finset E) (g : w.Matching N) :
      Past (eqLaw X E U) (fun z => w.update N scatter (s z)) Prod.fst := by
    induction N using Finset.induction_on generalizing s with
    | empty => simpa [Wiring.update_empty] using p
    | @insert e N he ih =>
      rw [coe_insert,← Set.singleton_union] at g
      simp only [after_insert he g]
      exact ih _ (p.advance w e (f:=fun x => x.1.2) measurable_fst.snd) (g.mono Set.subset_union_right)
  simpa [post] using aux id (start_section (T:=fun _ : X => U) (fun _ => hu)
    (f:=id) measurable_id) S.toFinset (by simpa using hm)

theorem past_local (h : Blend w S F) (g : Range T m U) :
    Past (localLaw U T F) (post w S) Prod.fst := by
  have := prob_eq X E g.upper
  obtain ⟨Y,hY,e⟩ := h.factor
  let v (p : Field X × Field X) := ∏ i, Real.exp (-(beta U (T i.2)) * Y i p)
  have hv : Measurable v :=
    Finset.measurable_fun_prod _ fun i _ => (measurable_const.mul (hY i)).exp
  let l := avg (eqLaw X E U) (portion U T F univ)
  have a := (track h.matchS g.upper).reweight (f := fun p => ENNReal.ofReal (v p/l))
    (hv.div_const _).ennreal_ofReal
  have eq : portion U T F univ = fun z => v ((post w S z).1,z.1) := by
    ext z; simp only [v,portion,e]
  unfold localLaw tilt
  conv => arg 1; arg 2; ext z; arg 1; lhs; rw [eq]
  exact a

omit [Fintype X] in
theorem second_nonneg (g : Range T m U) : 0 ≤ second m U :=
  div_nonneg (by positivity) (lower_pos g).le

omit [Fintype X] in
theorem budget_nonneg (g : Range T m U) : 0 ≤ budget m U := by
  unfold budget
  have := second_nonneg g
  positivity

theorem launch (h : Blend w S F) (g : Range T m U) :
    Estimate (localLaw U T F) (post w S) (fun _ => 0) (cap m U) (budget m U) 0 := by
  have := local_prob h g
  refine ⟨⟨(past_local h g).record (f:=fun _ => 0) measurable_const,memLp_const _,
    local_L2 h g⟩,Real.sqrt_nonneg _,le_add_of_nonneg_right (by linarith [second_nonneg g]),
    cap_mean h g,?_⟩
  intro a c
  unfold observe
  simp only [mul_zero,zero_add,add_zero]
  refine (linear_variance c (local_L2 h g) (row_bound h g)).trans ?_
  unfold budget size
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sum_nonneg fun _ _ =>
    sq_nonneg _)

end PureHeat.Gibbs
