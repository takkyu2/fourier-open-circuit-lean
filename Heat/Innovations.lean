module

public import Heat.Returns

/-! A finite-time isometry for the centered outputs. No spatial averaging or time limit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Circuit

open Gate Clock Classical

def xi (q : Gate.State) := (scatter q).1.1 - (q.1.1 + q.1.2)/2

@[fun_prop] theorem xi_meas : Measurable xi := by unfold xi; fun_prop
@[fun_prop] theorem delta_meas : Measurable delta := by unfold delta; fun_prop

variable {X E : Type*} {T : ℝ} {w : Wiring X E} {a : E → ℝ}
  {t u v : ℝ} {F G : Config X E → Config X E} {M N : Config X E → ℝ} {c d : ℝ}

/-- Second-moment increment after adjoining a segment to an arbitrary recorded past. -/
def Isometry (T : ℝ) (F : Config X E → Config X E) (M : Config X E → ℝ) (c : ℝ) : Prop :=
  let μ := eqLaw X E T
  ∀ (s : Config X E → Config X E) (r : Config X E → ℝ), MeasurePreserving s μ μ →
    Past μ s r → MemLp r 2 μ →
    MeasurePreserving (F ∘ s) μ μ ∧ Past μ (F ∘ s) (fun z => r z + M (s z)) ∧
    MemLp (fun z => r z + M (s z)) 2 μ ∧
    ms μ (fun z => r z + M (s z)) = ms μ r + c

theorem Isometry.join (h : Isometry T F M c) (k : Isometry T G N d) :
    Isometry T (G ∘ F) (fun s => M s + N (F s)) (c+d) := by
  intro s r mp p l
  obtain ⟨mp',p',l',e⟩ := h s r mp p l
  have y := k _ _ mp' p' l'
  rw [e] at y
  simpa only [add_assoc,Function.comp_def] using y

theorem Isometry.empty (T : ℝ) : Isometry T (id : Config X E → _) (fun _ => 0) 0 := by
  intro s r mp p l
  simp only [Function.id_comp,add_zero]
  exact ⟨mp,p,l,True.intro⟩

variable [Countable X] [Countable E]

theorem Isometry.start (h : Isometry T F M c) (ht : 0 < T) :
    MemLp M 2 (eqLaw X E T) ∧ ms (eqLaw X E T) M = c := by
  have := prob_eq X E ht
  have e := h id (fun _ => 0) (MeasurePreserving.id _)
    (start_section (T := fun _ => T) (fun _ => ht) (f := fun _ => 0) measurable_const)
    (memLp_const 0)
  simpa only [id_eq,zero_add,ms_zero] using e.2.2

theorem isometry_one (ht : 0 < T) (w : Wiring X E) (e : E) (x : ℝ) :
    Isometry T (pulse w e) (fun z => x * noise w e z) (x^2 * (T^2/2)) := by
  have := prob_eq X E ht
  intro s r mp p l
  have nm : MemLp (fun z => noise w e (s z)) 2 (eqLaw X E T) :=
    (noise_L2 w e ht).comp_measurePreserving mp
  have o : cov (eqLaw X E T) r (fun z => noise w e (s z)) = 0 :=
    p.orth w e Prod.snd measurable_snd (l.integrable_mul nm)
  refine ⟨(pulse_preserving w e ht).comp mp,?_,l.add (nm.const_mul x),?_⟩
  · exact p.advance w e (f := fun b => b.1.2 + x *
      (b.2.1 - ((pair w e b.1.1).1 + (pair w e b.1.1).2)/2)) (by fun_prop)
  · rw [ms_add l (nm.const_mul x),ms_const_mul,ms_push mp (measurable_noise w e),
      noise_ms w e ht,cov_mul_right,o,mul_zero,mul_zero,add_zero]

theorem isometry_matching (ht : 0 < T) (x : E → ℝ) (S : Finset E) (hm : w.Matching S) :
    Isometry T (w.update S scatter) (fun z => ∑ e ∈ S, x e * xi (w.get z e))
      (∑ e ∈ S, x e ^2 * (T^2/2)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [coe_empty,show w.update ∅ scatter = id from funext (w.update_empty scatter),sum_empty]
    exact Isometry.empty _
  | @insert e S he ih =>
    rw [coe_insert,← Set.singleton_union] at hm ⊢
    have hd : Disjoint {e} (S : Set E) := Set.disjoint_singleton_left.mpr he
    have h := (isometry_one ht w e (x e)).join (ih (hm.mono Set.subset_union_right))
    have hf : w.update ↑S scatter ∘ pulse w e = w.update ({e} ∪ ↑S) scatter :=
      funext fun z => hm.combine hd z scatter
    have eq (s : Config X E) :
        (∑ f ∈ S, x f * xi (w.get (pulse w e s) f)) = ∑ f ∈ S, x f * xi (w.get s f) :=
      sum_congr rfl fun f h => by rw [pulse,hm.other hd s scatter h]
    simp only [hf,eq] at h
    simp only [sum_insert he]
    exact h

omit [Countable X] [Countable E] in
theorem isometry_cost_edge (hs : Spaced w a) (e : E) (h : u ≤ t + step) :
    (returns a e t u).card = if e ∈ active a t u then 1 else 0 := by
  split
  · next he =>
    obtain ⟨m,hm⟩ := he
    refine Finset.card_eq_one.mpr ⟨m,?_⟩
    ext n
    rw [mem_returns,mem_singleton]
    exact ⟨fun hn => hs.unique h hn hm,fun p => p.symm ▸ hm⟩
  · next he =>
    rw [Finset.card_eq_zero]
    exact eq_empty_of_forall_notMem fun n hn => he ⟨n,(mem_returns _).mp hn⟩

section Finite
variable [Fintype E]

def cost (T : ℝ) (a x : E → ℝ) (t u : ℝ) : ℝ :=
  ∑ e, ((returns a e t u).card : ℝ) * (x e^2 * (T^2/2))

def innovations (w : Wiring X E) (a x : E → ℝ) (t u : ℝ) :=
  total w a (fun e q => x e * xi q) t u

omit [Countable X] [Countable E] in
theorem cost_add (T : ℝ) (a x : E → ℝ) (h : t ≤ u) (k : u ≤ v) :
    cost T a x t v = cost T a x t u + cost T a x u v := by
  unfold cost
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [returns_count a e (h.trans k),returns_count a e h,returns_count a e k]
  ring

omit [Countable X] [Countable E] in
theorem cost_small (T : ℝ) (hs : Spaced w a) (x : E → ℝ) (h : u ≤ t + step) :
    cost T a x t u = ∑ e ∈ events a t u, x e^2 * (T^2/2) := by
  simp only [cost,isometry_cost_edge hs _ h,events,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp

omit [Countable E] in
theorem isometry_interval (ht : 0 < T) (hs : Spaced w a) (x : E → ℝ) (h : t ≤ u) :
    Isometry T (route w a t u) (innovations w a x t u) (cost T a x t u) := by
  refine byIntervals (fun r s => Isometry T (route w a r s)
    (innovations w a x r s) (cost T a x r s)) ?_ ?_ h
  · intro t u hu hv
    have hm : w.Matching (↑(events a t u)) := by rw [events_set]; exact hs.active_matching hv
    rw [hs.run hu hv,cost_small T hs _ hv,innovations,funext (hs.total_small _ hv),
      ← events_set (a := a) (t := t) (u := u)]
    exact isometry_matching ht x _ hm
  · intro t u v hu hv ih ik
    have e := ih.join ik
    have f : route w a u v ∘ route w a t u = route w a t v := funext (hs.via _ _ _)
    rw [cost_add T a x hu hv,innovations,funext (hs.total_add _ hu hv),← f]
    exact e

omit [Countable E] in
theorem innovations_ms (ht : 0 < T) (hs : Spaced w a) (x : E → ℝ) (h : t ≤ u) :
    MemLp (innovations w a x t u) 2 (eqLaw X E T) ∧
    ms (eqLaw X E T) (innovations w a x t u) = cost T a x t u :=
  (isometry_interval ht hs x h).start ht

omit [Countable X] [Countable E] in
theorem cost_error (T : ℝ) (a x : E → ℝ) (h : t ≤ u) :
    |cost T a x t u - (u-t) * ((∑ e, x e^2) * (T^2/2))| ≤ (∑ e, x e^2) * (T^2/2) := by
  unfold cost
  rw [sum_mul,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ x e^2 * (T^2/2) by positivity)]
  exact mul_le_of_le_one_left (by positivity) (returns_error a e h)

end Finite

end PureHeat.Circuit
