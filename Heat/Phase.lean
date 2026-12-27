module

public import Heat.Projection

/-! The oscillator phases are genuine independent circle coordinates in equilibrium. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

open Clock Circuit Band Classical Real

theorem safe_set (X E : Type*) [Countable X] [Countable E] :
    MeasurableSet {z : Config X E | safe z} := by
  have hr : MeasurableSet {x | ready x} := Gate.unit_meas.inter Gate.meas_irr
  have h (i j : X) :
      MeasurableSet {z : Config X E | Gate.fuel (z.1.1 i, z.1.2 j)} := by
    have a : Measurable (fun z : Config X E => z.1.1 i) := by fun_prop
    have b : Measurable (fun z : Config X E => z.1.2 j) := by fun_prop
    exact (measurableSet_lt measurable_const a).inter ((measurableSet_lt measurable_const b).inter
      ((a Gate.meas_irr).inter ((b Gate.meas_irr).inter ((a.add b) Gate.meas_irr))))
  simp only [safe,dry,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter (h i)) ?_
  exact (MeasurableSet.iInter fun e => (show Measurable (fun z : Config X E => z.2.1 e) by fun_prop) hr).inter
    (MeasurableSet.iInter fun e => (show Measurable (fun z : Config X E => z.2.2 e) by fun_prop) hr)

namespace Lattice

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {T : ℝ}

theorem mesh_meas (hd : dimensions d) (ha : short b a) (t u : ℝ) :
    Measurable (mesh b a t u) := (ha.spacing hd).meas _ _

theorem vel_cont (hd : dimensions d) (ha : short b a) (i : X) (z : StateX X d) :
    Continuous (fun t => vel b a i t z) := by
  by_cases hz : safe z.1
  · simp only [vel,hz,ite_true]; exact speed_cont hd ha hz i (z.2 i) 0
  · simp only [vel,hz,ite_false]; exact continuous_const

variable [Countable X]

theorem prob_full (X : Type*) (d : ℕ) (ht : 0 < T) : IsProbabilityMeasure (lawAll X d T) := by
  have := prob_eq X (Links X d) ht; infer_instance

theorem sae (ht : 0 < T) : ∀ᵐ z ∂lawX X d T, safe z.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_safe (T := fun _ => T) (fun _ => ht))

theorem vel_meas (hd : dimensions d) (ha : short b a) (i : X) (t : ℝ) :
    Measurable (vel b a i t) := by
  have m : Measurable (fun z : StateX X d => mesh b a 0 t z.1) :=
    (mesh_meas hd ha 0 t).comp measurable_fst
  have p : Measurable (fun z : StateX X d => component b a true i t (mesh b a 0 t z.1)) :=
    (meas_component hd ha true i t).comp m
  have q : Measurable (fun z : StateX X d => rate b a true i t (mesh b a 0 t z.1)) :=
    (meas_rate hd ha true i t).comp m
  unfold vel speed spinV radial omega
  exact Measurable.ite (measurable_fst (safe_set _ _)) (by unfold radius; fun_prop) measurable_const

omit [Countable X] in
theorem displ_meas (hd : dimensions d) (ha : short b a) (i : X) (t : ℝ) :
    Measurable (displ b a i t) := by
  have m : Measurable (fun z : StateX X d => mesh b a 0 t z.1) :=
    (mesh_meas hd ha 0 t).comp measurable_fst
  have p : Measurable (fun z : StateX X d => component b a true i t (mesh b a 0 t z.1)) :=
    (meas_component hd ha true i t).comp m
  unfold displ oscillatorX spinX radius
  fun_prop

def budget (b : Moves X d) (a : X → ℝ) (i : X) (t : ℝ) (z : StateX X d) :=
  port true i (front b a t (mesh b a 0 t z.1)) + port true i (back b a t (mesh b a 0 t z.1))

theorem budget_int (hd : dimensions d) (ha : short b a) (ht : 0 < T) (i : X) (t : ℝ) :
    Integrable (budget b a i t) (lawX X d T) ∧
    (∫ z, budget b a i t z ∂lawX X d T) = 2*T := by
  have := prob_eq X (Links X d) ht
  have m (u : ℝ) : MeasurePreserving (fun z => mesh b a t u (mesh b a 0 t z.1))
      (lawX X d T) (eqLaw X (Links X d) T) :=
    ((ha.spacing hd).mp ht t u).comp (((ha.spacing hd).mp ht 0 t).comp measurePreserving_fst)
  have p : MemLp (port true i) 2 (eqLaw X (Links X d) T) :=
    port_L2 (t := fun _ => T) (fun _ => ht) _ _
  have l (u) : Integrable (fun z => port true i (mesh b a t u (mesh b a 0 t z.1))) (lawX X d T) :=
    (p.comp_measurePreserving (m u)).integrable (by norm_num)
  refine ⟨(l _).add (l _),?_⟩
  unfold budget front back
  rw [integral_add (l _) (l _),expect_push (m _) (meas_port _ _),expect_push (m _) (meas_port _ _),
    port_mean (t := fun _ => T) (fun _ => ht),two_mul]

theorem from_budget (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    {f : StateX X d → ℝ} (mf : Measurable f) {C : ℝ} {i : X} {t : ℝ}
    (h : ∀ z, safe z.1 → f z ^2 ≤ C*budget b a i t z) :
    MemLp f 2 (lawX X d T) ∧ ms (lawX X d T) f ≤ C*(2*T) := by
  obtain ⟨h₁,h₂⟩ := budget_int hd ha ht i t
  have e : ∀ᵐ z ∂lawX X d T, f z ^2 ≤ C*budget b a i t z := (sae ht).mono h
  have k : Integrable (fun z => f z ^2) (lawX X d T) := by
    refine (h₁.const_mul C).mono' ((mf.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [e] with z hz
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr k,?_⟩
  have b := integral_mono_ae k (h₁.const_mul C) e
  rw [integral_const_mul,h₂] at b
  exact b

theorem vel_power (hd : dimensions d) (ha : short b a) (ht : 0 < T) (i : X) :
    ∃ B, Process.Power (lawX X d T) (vel b a i) B := by
  obtain ⟨L,hl,k⟩ := smoothBound
  have e (t : ℝ) : MemLp (vel b a i t) 2 (lawX X d T) ∧
      ms (lawX X d T) (vel b a i t) ≤ speedConst L * (2*T) := by
    apply from_budget hd ha ht (vel_meas hd ha i t) (i := i) (t := t)
    intro z hz
    rw [vel,ite_eq_left hz]
    exact speed_bound hd ha (mesh_safe hd ha 0 t hz) hl k i (z.2 i) t
  exact ⟨_,measurable_uncurry_of_continuous_of_measurable (vel_cont hd ha i) (vel_meas hd ha i),
    vel_cont hd ha i,fun t => (e t).1,fun t => (e t).2⟩

theorem displ_L2 (hd : dimensions d) (ha : short b a) (ht : 0 < T) (i : X) (t : ℝ) :
    MemLp (displ b a i t) 2 (lawX X d T) ∧
    ms (lawX X d T) (displ b a i t) ≤ (1/π)*(2*T) := by
  apply from_budget hd ha ht (displ_meas hd ha i t) (i := i) (t := t)
  intro z hz
  have hz' := mesh_safe hd ha 0 t hz
  refine (amp_sq (component_pos hd ha hz' true i t).le _).trans ?_
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (component_le hd ha hz' true i t) pi_pos.le

end Lattice

end PureHeat
