module

public import Heat.BinRate
public import Heat.Resample

/-! The signed tests have exactly matching equilibrium means, including finite resolutions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Grid Classical
variable {p : Pair} {z : State} {c : Code} {r k : ℕ} {ψ : Code → ℝ} {v : ℝ}

variable {f g : Pair → ℝ} {L : State → ℝ} {B C M : ℝ}

variable {T : ℝ}
open Circuit

abbrev pairLaw (T : ℝ) := (Gate.law T).prod (Gate.law T)

theorem pair_prob (ht : 0 < T) : IsProbabilityMeasure (pairLaw T) := by
  have := prob ht
  unfold pairLaw;infer_instance

theorem Link.mean (h : Link f g M L) (ht : 0 < T) :
    (∫ p, f p ∂pairLaw T) = ∫ p, g p ∂pairLaw T := by
  have := joint_prob ht
  have := pair_prob ht
  have a : Integrable L (joint T) := by
    refine (integrable_const M).mono' h.meas.aestronglyMeasurable ?_
    filter_upwards [ae_clean ht] with z hz
    rw [Real.norm_eq_abs];exact h.small _ hz
  have b := ((backward_gibbs ht).integrable_comp h.meas.aestronglyMeasurable).mpr a
  have k := expect_push (backward_gibbs ht) h.meas
  change (∫ z, (L ∘ backward) z ∂(pairLaw T).prod (coin.prod coin)) =
    ∫ z, L z ∂(pairLaw T).prod (coin.prod coin) at k
  change Integrable L ((pairLaw T).prod (coin.prod coin)) at a
  change Integrable (L ∘ backward) ((pairLaw T).prod (coin.prod coin)) at b
  rw [integral_prod _ b,integral_prod _ a] at k
  refine Eq.trans ?_ (k.symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [ae_fuel ht,a.prod_right_ae] with p hp i
    rw [integral_prod_symm _ i]
    exact (show (∫ v, ∫ u, L (p,u,v) ∂coin ∂coin) = f p from
      (integral_congr_ae (ae_seed.mono fun v hv => (h.sides p hp v hv).1)).trans (by simp)).symm
  · refine integral_congr_ae ?_
    filter_upwards [ae_fuel ht,b.prod_right_ae] with p hp i
    rw [integral_prod _ i]
    exact (integral_congr_ae (ae_seed.mono fun v hv => (h.sides p hp v hv).2)).trans (by simp)


theorem Link.rename_left {a : Pair → ℝ} (h : Link f g M L) (e : ∀ p, fuel p → a p = f p) :
    Link a g M L := ⟨h.meas,h.small,fun p hp v hv => by rw [e p hp];exact h.sides p hp v hv⟩

theorem Access.regular (h : Access f g) :
    ∃ (a : ℕ → Pair → ℝ) (B : ℝ), (∀ n, Probe B (a n)) ∧
    (∀ n, ∃ M L, Link (a n) g M L) ∧
    ∀ p, fuel p → Tendsto (fun n => a n p) atTop (𝓝 (f p)) := by
  obtain ⟨w,b,k,u,v⟩ := h
  choose M L q using u
  choose a m e using fun n => (q n).meas_left
  refine ⟨a,|b|,fun n => ⟨abs_nonneg _,m n,?_⟩,fun n => ⟨_,_,(q n).rename_left (e n)⟩,?_⟩
  · intro p hp
    rw [e n p hp];exact (k n p hp).trans (le_abs_self _)
  · intro p hp
    exact (v p hp).congr' (Eventually.of_forall fun n => (e n p hp).symm)

theorem Probe.diff (p : Probe B f) (q : Probe C g) :
    Probe (B+C) (fun z => f z-g z) :=
  ⟨add_nonneg p.nonneg q.nonneg,p.meas.sub q.meas,
    fun z h => (abs_sub _ _).trans (add_le_add (p.small z h) (q.small z h))⟩

theorem Probe.lp (h : Probe B f) (ht : 0 < T) : MemLp f 2 (pairLaw T) := by
  have := pair_prob ht
  exact bounded_lp h.meas ((ae_fuel ht).mono h.small)


theorem Access.approx (h : Access f g) (hf : Probe B f) (ht : 0 < T) :
    ∃ (a : ℕ → Pair → ℝ) (U : ℝ), (∀ n, Probe U (a n)) ∧
      (∀ n, ∃ M L, Link (a n) g M L) ∧
      (∀ n, (∫ p, a n p - f p ∂pairLaw T) = 0) ∧
      Tendsto (fun n => ms (pairLaw T) (fun p => a n p-f p)) atTop (𝓝 0) := by
  have := pair_prob ht
  obtain ⟨a,U,m,u,v⟩ := h.regular
  have e (n) : (∫ p, a n p ∂pairLaw T) = ∫ p, g p ∂pairLaw T := by
    obtain ⟨_,_,k⟩ := u n; exact k.mean ht
  have w : Tendsto (fun n => ∫ p, a n p ∂pairLaw T) atTop (𝓝 (∫ p, f p ∂pairLaw T)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => U)
      (fun n => (m n).meas.aestronglyMeasurable) (integrable_const _) ?_ ((ae_fuel ht).mono v)
    exact fun n => (ae_fuel ht).mono fun p hp => by rw [Real.norm_eq_abs];exact (m n).small p hp
  have k : (∫ p, f p ∂pairLaw T) = ∫ p, g p ∂pairLaw T := by
    simp_rw [e] at w
    exact tendsto_nhds_unique w tendsto_const_nhds
  refine ⟨a,U,m,u,fun n => ?_,?_⟩
  · rw [integral_sub ((m n).lp ht |>.integrable (by norm_num))
      (hf.lp ht |>.integrable (by norm_num)),k,e,sub_self]
  · have z : Tendsto (fun n => ms (pairLaw T) (fun p => a n p-f p)) atTop
        (𝓝 (∫ _p, (0:ℝ) ∂pairLaw T)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (U+B)^2)
        (fun n => (((m n).diff hf).meas.pow_const 2).aestronglyMeasurable)
        (integrable_const _) ?_ ?_
      · intro n
        filter_upwards [ae_fuel ht] with p hp
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr ((((m n).diff hf).small p hp).trans (le_abs_self _))
      · filter_upwards [ae_fuel ht] with p hp
        simpa only [sub_self,zero_pow (by norm_num : 2 ≠ 0)] using ((v p hp).sub_const (f p)).pow 2
    simpa only [integral_zero] using z

end PureHeat.Charges
