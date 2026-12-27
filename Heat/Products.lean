module

public import Heat.Ensemble

/-! Independent coordinate replacements and rearrangements of product measures. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Product

open Classical Function

section
variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D]

theorem rotate (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : A × B × C => (x.2.1,x.1,x.2.2))
      (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) := by
  exact (measurePreserving_prodAssoc ν μ ρ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
      ((measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc))

theorem shuffle (μ : Measure A) (ν : Measure B) (ρ : Measure C) (η : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite η] :
    MeasurePreserving (fun x : (A × B) × C × D => ((x.1.1,x.2.1),x.1.2,x.2.2))
      ((μ.prod ν).prod (ρ.prod η)) ((μ.prod ρ).prod (ν.prod η)) := by
  exact ((measurePreserving_prodAssoc μ ρ (ν.prod η)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (rotate ν ρ η)).comp (measurePreserving_prodAssoc μ ν (ρ.prod η)))

theorem combine {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} {η : Measure D}
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite η]
    {u : Measure U} {v : Measure V} {f : A × C → U} {g : B × D → V}
    (hf : MeasurePreserving f (μ.prod ρ) u) (hg : MeasurePreserving g (ν.prod η) v) :
    MeasurePreserving (fun x : (A × B) × C × D => (f (x.1.1,x.2.1),g (x.1.2,x.2.2)))
      ((μ.prod ν).prod (ρ.prod η)) (u.prod v) :=
  (hf.prod hg).comp (shuffle _ _ _ _)

end

def resample {I A : Type*} (i : I) (z : A × (I → A)) := update z.2 i z.1

variable {I A : Type*} [MeasurableSpace A]

@[fun_prop] theorem meas_resample (i : I) : Measurable (resample (A := A) i) :=
  measurable_update'.comp measurable_swap

theorem resample_preserving (μ : I → Measure A) [∀ i, IsProbabilityMeasure (μ i)] (i : I) :
    MeasurePreserving (resample i) ((μ i).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  refine ⟨meas_resample i,Measure.eq_infinitePi μ ?_⟩
  intro s t ht
  have h : MeasurableSet (Set.pi (s : Set I) t) :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun k _ => ht k)
  rw [Measure.map_apply (meas_resample i) h]
  by_cases hi : i ∈ s
  · have e : resample i ⁻¹' Set.pi (s : Set I) t =
        t i ×ˢ Set.pi (↑(s.erase i) : Set I) t := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, mem_coe,mem_erase,resample]
      constructor
      · intro hz
        exact ⟨by simpa using hz i hi,fun j hj => by simpa [hj.1] using hz j hj.2⟩
      · intro hz j hj
        by_cases eq : j = i
        · subst j; simpa using hz.1
        · simpa [eq] using hz.2 j ⟨eq,hj⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi μ (fun k _ => ht k),
      Finset.mul_prod_erase _ (fun k => μ k (t k)) hi]
  · have e : resample i ⁻¹' Set.pi (s : Set I) t = Set.univ ×ˢ Set.pi (s : Set I) t := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, mem_coe, resample,
        Set.mem_univ,true_and]
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    rw [e,Measure.prod_prod, measure_univ, one_mul,Measure.infinitePi_pi μ (fun k _ => ht k)]

open Gate
variable {X E : Type*} (w : Wiring X E) (e : E)

def install (i j : X) (p : Field X) (q : Pair) : Field X :=
  (update p.1 i q.1,update p.2 j q.2)

def plug (s : Config X E) (z : Gate.State) : Config X E :=
  (install (w.src e) (w.dst e) s.1 z.1,install e e s.2 z.2)

theorem plug_preserving {T : ℝ} (ht : 0 < T) :
    MeasurePreserving (fun p : Gate.State × Config X E => plug w e p.2 p.1)
      ((joint T).prod (sectionLaw E (fun _ : X => T))) (sectionLaw E (fun _ : X => T)) := by
  have := prob ht
  exact combine
    (combine (resample_preserving (fun _ => law T) (w.src e))
      (resample_preserving (fun _ => law T) (w.dst e)))
    (combine (resample_preserving (fun _ => coin) e) (resample_preserving (fun _ => coin) e))

theorem get_plug (s : Config X E) (z : Gate.State) : w.get (plug w e s z) e = z := by
  simp [Wiring.get,plug,install]

theorem single_apply (s : Config X E) (F : Gate.State → Gate.State) :
    w.update {e} F s = plug w e s (F (w.get s e)) := by
  apply Wiring.update_eq
  · rintro f (rfl : f = e); rw [get_plug]
  · intro i h; simp only [Wiring.onPort,Set.mem_singleton_iff, exists_eq_left] at h
    simp [plug, install,Ne.symm h]
  · intro i h; simp only [Wiring.onPort,Set.mem_singleton_iff, exists_eq_left] at h
    simp [plug, install,Ne.symm h]
  · intro f h; simp [plug,install,show f ≠ e from h]
  · intro f h; simp [plug,install,show f ≠ e from h]

theorem single_plug (s : Config X E) (z : Gate.State) (F : Gate.State → Gate.State) :
    w.update {e} F (plug w e s z) = plug w e s (F z) := by
  rw [single_apply,get_plug]
  simp [plug,install]

theorem single_preserving {T : ℝ} (ht : 0 < T) {F : Gate.State → Gate.State}
    (hf : MeasurePreserving F (joint T) (joint T)) :
    MeasurePreserving (w.update {e} F) (sectionLaw E (fun _ : X => T))
      (sectionLaw E (fun _ : X => T)) := by
  have := joint_prob ht
  have := prob_section E (X := X) (T := fun _ => T) (fun _ => ht)
  have p := plug_preserving w e ht
  have a := p.comp (hf.prod (MeasurePreserving.id (sectionLaw E (fun _ : X => T))))
  have f := w.measurable_update {e} hf.measurable
  refine ⟨f,?_⟩
  nth_rw 1 [← p.map_eq]
  rw [Measure.map_map f p.measurable]
  simpa only [Function.comp_def, single_plug,Prod.map_def,id_eq] using a.map_eq

theorem finite_preserving {w : Wiring X E} {T : ℝ} (ht : 0 < T) {F : Gate.State → Gate.State}
    (hf : MeasurePreserving F (joint T) (joint T)) (s : Finset E) (hm : w.Matching ↑s) :
    MeasurePreserving (w.update (↑s) F) (sectionLaw E (fun _ : X => T))
      (sectionLaw E (fun _ : X => T)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [coe_empty,show w.update ∅ F = id from funext (w.update_empty F)]
    exact MeasurePreserving.id _
  | @insert e s he ih =>
    rw [coe_insert,← Set.singleton_union] at hm ⊢
    have d : Disjoint {e} (s : Set E) := Set.disjoint_singleton_left.mpr he
    rw [show w.update ({e} ∪ ↑s) F = w.update ↑s F ∘ w.update {e} F from
      funext fun _ => (hm.combine d _ F).symm]
    exact (ih (hm.mono Set.subset_union_right)).comp (single_preserving _ _ ht hf)

end PureHeat.Product
