module

public import Heat.Estimate

/-! Concatenation across all returns of the autonomous circuit. A uniform joint variance bound. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Stats

open Clock Circuit Classical

variable {X E Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → Config X E} {r : Ω → ℝ} {M C D : ℝ} {w : Wiring X E} {a : E → ℝ} {t u v : ℝ}

def pay (w : Wiring X E) (x : E → ℝ) (S : Finset E) (s : Config X E) :=
  ∑ e ∈ S, x e * transfer w e s

theorem pay_split {e : E} {S : Finset E} [DecidableEq E] (he : e ∉ S)
    (hm : w.Matching ({e} ∪ (S : Set E))) (x : E → ℝ) (z : Config X E) :
    pay w x (insert e S) z = x e * transfer w e z + pay w x S (pulse w e z) := by
  have hd : Disjoint {e} (S : Set E) := Set.disjoint_singleton_left.mpr he
  unfold pay
  rw [sum_insert he]
  congr 1
  refine sum_congr rfl fun f hf => ?_
  change x f * delta (w.get z f) = x f * delta (w.get (pulse w e z) f)
  rw [pulse,hm.other hd z Gate.scatter hf]

theorem after_insert {e : E} {S : Finset E} [DecidableEq E] (he : e ∉ S)
    (hm : w.Matching ({e} ∪ (S : Set E))) (z : Config X E) :
    w.update (↑(insert e S)) Gate.scatter z = w.update S Gate.scatter (pulse w e z) := by
  rw [coe_insert,← Set.singleton_union,pulse,hm.combine (Set.disjoint_singleton_left.mpr he)]

theorem Stage.batch (h : Stage μ s r) (S : Finset E) (hm : w.Matching S) :
    Stage μ (fun z => w.update S Gate.scatter (s z)) r := by
  induction S using Finset.induction_on generalizing s with
  | empty => simpa [Wiring.update_empty] using h
  | @insert e S he ih =>
    rw [coe_insert,← Set.singleton_union] at hm
    simp only [after_insert he hm]
    exact ih (h.pass w e) (hm.mono Set.subset_union_right)

variable [Fintype X]

theorem Estimate.batch (h : Estimate μ s r M C D) (S : Finset E) (hm : w.Matching S) (x : E → ℝ) :
    Estimate μ (fun z => w.update S Gate.scatter (s z))
      (fun z => r z + pay w x S (s z)) M C (D + C * ∑ e ∈ S, x e ^2) := by
  induction S using Finset.induction_on generalizing s r D with
  | empty => simpa [Wiring.update_empty,pay] using h
  | @insert e S he ih =>
    rw [coe_insert,← Set.singleton_union] at hm
    simp only [after_insert he hm,pay_split he hm,sum_insert he,mul_add,← add_assoc]
    exact ih (h.pass w e (x e)) (hm.mono Set.subset_union_right)

variable [Fintype E]

omit [Fintype X] in
theorem Stage.run (h : Stage μ s r) (hs : Spaced w a) (h₁ : t ≤ u) :
    Stage μ (fun z => route w a t u (s z)) r := by
  suffices q : ∀ s, Stage μ s r → Stage μ (fun z => route w a t u (s z)) r from q _ h
  refine byIntervals (fun t u => ∀ s, Stage μ s r → Stage μ (fun z => route w a t u (s z)) r) ?_ ?_ h₁
  · intro t u ht hu s h
    rw [hs.run ht hu,← events_set]
    exact h.batch _ (by rw [events_set]; exact hs.active_matching hu)
  · intro t u v _ _ p q s h
    simpa only [hs.via] using q _ (p s h)

def price (a x : E → ℝ) (t u : ℝ) := ∑ e, ((returns a e t u).card : ℝ) * x e ^2

omit [Fintype X] in
theorem price_add (a x : E → ℝ) (h : t ≤ u) (k : u ≤ v) :
    price a x t v = price a x t u + price a x u v := by
  unfold price
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [returns_count _ _ (h.trans k), returns_count _ _ h, returns_count _ _ k]
  ring

omit [Fintype X] in
theorem price_small (hs : Spaced w a) (x : E → ℝ) (h : u ≤ t+step) :
    price a x t u = ∑ e ∈ events a t u, x e^2 := by
  simp only [price,isometry_cost_edge hs _ h,events,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp

omit [Fintype X] in
theorem price_bound (a x : E → ℝ) (h : t ≤ u) :
    price a x t u ≤ (u-t+1) * ∑ e, x e^2 := by
  unfold price
  rw [mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
    (by linarith [(abs_le.mp (returns_error a e h)).2]) (sq_nonneg _)

theorem Estimate.run (h : Estimate μ s r M C D) (hs : Spaced w a) (h₁ : t ≤ u) (x : E → ℝ) :
    Estimate μ (fun z => route w a t u (s z))
      (fun z => r z + impulse w a x t u (s z)) M C (D + C * price a x t u) := by
  let P := fun t u => ∀ (s : Ω → Config X E) (r : Ω → ℝ) (D : ℝ), Estimate μ s r M C D →
    Estimate μ (fun z => route w a t u (s z)) (fun z => r z + impulse w a x t u (s z))
      M C (D + C * price a x t u)
  suffices P t u from this _ _ _ h
  refine byIntervals P ?_ ?_ h₁
  · intro t u ht hu s r D h
    have k := h.batch (events a t u) (by rw [events_set];exact hs.active_matching hu) x
    rw [events_set] at k
    simp only [price_small hs x hu,impulse,hs.total_small _ hu,hs.run ht hu]
    exact k
  · intro t u v ht hu p q s r D h
    have k := q _ _ _ (p s r D h)
    simp only [hs.via,impulse,add_assoc] at k
    simp only [price_add _ _ ht hu,impulse,hs.total_add _ ht hu,mul_add]
    exact k

theorem Estimate.advance (h : Estimate μ s r M C D) (hs : Spaced w a) (h₁ : t ≤ u) :
    Estimate μ (fun z => route w a t u (s z)) r M C D := by
  simpa [price,impulse,total,onWire] using h.run hs h₁ (fun _ => 0)

end PureHeat.Stats
