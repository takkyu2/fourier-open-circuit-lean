module

public import Heat.Ends

/-! A bound on physical flux variance for every real test on the set of links. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R : ℝ}
  {z : PhaseSpace X d} {i : Port X}

variable [Fintype X] {U m : ℝ} {T : X → ℝ}

/-- A matched layer has no two incident transfers at a given A-port. -/
theorem pending_as_sum (hd : dimensions d) (ha : short b a) (t : ℝ) (c : Links X d → ℝ) :
    ∃ f : Coeff X, size f ≤ ∑ e, c e ^2 ∧ ∀ z : PhaseSpace X d,
      ∑ e, c e * pending b a t e z =
        (∑ i, f i * seen b a t i z) - point f (arrive b a (t+eps) z) := by
  let S := (inside a d t).toFinset
  have h : Set.InjOn (A (wiring b)) ↑S := by
    have k : (wiring b).Matching (inside a d t) := (ha.spacing hd).active_matching (eps_step t)
    have eq : (↑S : Set (Links X d)) = inside a d t := by simp [S]
    rw [eq]
    exact fun _ he _ hf e => k.1 he hf (congrArg Prod.snd e)
  refine ⟨inject S (A (wiring b)) c,?_,fun z => ?_⟩
  · rw [size,inject_sq h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [← sum_subset (subset_univ S) (fun e _ he => by
    rw [pending_off hd ha (by simpa [S] using he),mul_zero])]
  unfold point dot
  rw [inject_sum, inject_sum,← sum_sub_distrib]
  exact sum_congr rfl fun e he => by rw [pending_port hd ha (by simpa [S] using he),mul_sub]; rfl

theorem pending_var (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (c : Links X d → ℝ) :
    var (conditional U T b a) (fun z => ∑ e, c e * pending b a t e z) ≤
      6*Gibbs.budget m U * ∑ e, c e ^2 := by
  have := conditional_prob hd ha g
  obtain ⟨f,h,eq⟩ := pending_as_sum hd ha t c
  have a₁ : MemLp (fun z => ∑ i, f i * seen b a t i z) 2 (conditional U T b a) :=
    memLp_finsetSum univ fun i _ => (seen_L2 hd ha g ht i).const_mul (f i)
  simp only [eq]
  refine (var_sub_le a₁ (cut_point_L2 hd ha g ht.right f)).trans ?_
  linarith [seen_var hd ha g ht f,cut_var hd ha g ht.right f,
    mul_le_mul_of_nonneg_left h (budget_nonneg g)]


theorem whole_var (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : 0 ≤ t)
    (c : Links X d → ℝ) :
    var (conditional U T b a) (fun z => ∑ e, c e * whole b a t e z) ≤
      Gibbs.budget m U * (t+1) * ∑ e, c e ^2 := by
  have := conditional_prob hd ha g
  have f : eps ≤ eps+t := le_add_of_nonneg_right ht
  have h := ((starting hd ha g).run (ha.spacing hd) f c).record
  simp only [zero_add,impulse,Clock.total,onWire,← mul_sum] at h
  refine h.trans ?_
  have k := price_bound (phase d a) c f
  rw [add_sub_cancel_left] at k
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left k (budget_nonneg g)

theorem through_var (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (c : Links X d → ℝ) :
    var (conditional U T b a) (fun z => ∑ e, c e * through b a t e z) ≤
      4*Gibbs.budget m U * (t+13) * ∑ e, c e ^2 := by
  have := conditional_prob hd ha g
  have h₁ : MemLp (fun z => ∑ e, c e * whole b a t e z) 2 (conditional U T b a) :=
    memLp_finsetSum univ fun i _ => (whole_L2 hd ha g t i).const_mul (c i)
  have h₂ (u) (hu : ReadTime u) :
      MemLp (fun z => ∑ e, c e * pending b a u e z) 2 (conditional U T b a) :=
    memLp_finsetSum univ fun i _ => (pending_L2 hd ha g hu i).const_mul (c i)
  simp only [through_split hd ha ht.nonneg,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  refine (var_three h₁ (h₂ 0 (.inl rfl)) (h₂ t ht)).trans ?_
  linarith [whole_var hd ha g ht.nonneg c,pending_var hd ha g (t:=0) (.inl rfl) c,
    pending_var hd ha g ht c]

end PureHeat.Lattice
