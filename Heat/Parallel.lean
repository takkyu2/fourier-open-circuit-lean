module

public import Heat.Canonical

/-! Local scatterings on a finite or infinite matching of A and B ports. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

open Classical
variable {X E : Type*}

namespace Wiring

variable (w : Wiring X E)

variable {w} {S R : Set E} {e : E} {v : E → X} {F B : Gate.State → Gate.State}

theorem write_used (h : S.InjOn v) (f : E → ℝ) (p : X → ℝ) (he : e ∈ S) :
    write v S f p (v e) = f e := by
  have ha : onPort v S (v e) := ⟨e,he,rfl⟩
  rw [write,dite_eq_left ha,h ha.choose_spec.1 he ha.choose_spec.2]

theorem write_off {i : X} (h : ¬onPort v S i) (f : E → ℝ) (p : X → ℝ) :
    write v S f p i = p i := by rw [write,dite_eq_right h]

theorem Matching.get_update (hm : w.Matching S) (s : Config X E) (F : Gate.State → Gate.State)
    (he : e ∈ S) : w.get (w.update S F s) e = F (w.get s e) := by
  simp only [get,update,write_used hm.1 _ _ he,write_used hm.2 _ _ he,
    ite_eq_left he,Prod.mk.eta]

theorem update_eq (s t : Config X E) (ha : ∀ e ∈ S, w.get t e = F (w.get s e))
    (hx : ∀ i, ¬onPort w.src S i → t.1.1 i = s.1.1 i)
    (hy : ∀ i, ¬onPort w.dst S i → t.1.2 i = s.1.2 i)
    (hu : ∀ e ∉ S, t.2.1 e = s.2.1 e)
    (hv : ∀ e ∉ S, t.2.2 e = s.2.2 e) :
    w.update S F s = t := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    (Prod.ext (funext fun e => ?_) (funext fun e => ?_))
  · by_cases h : onPort w.src S i
    · simp only [update,write,dite_eq_left h,← ha _ h.choose_spec.1]
      simp only [get,h.choose_spec.2]
    · simp only [update,write_off h,hx i h]
  · by_cases h : onPort w.dst S i
    · simp only [update,write,dite_eq_left h,← ha _ h.choose_spec.1]
      simp only [get,h.choose_spec.2]
    · simp only [update,write_off h,hy i h]
  · by_cases h : e ∈ S
    · simp only [update,ite_eq_left h,← ha _ h]
      rfl
    · simp [update,h,hu e h]
  · by_cases h : e ∈ S
    · simp only [update,ite_eq_left h,← ha _ h]
      rfl
    · simp [update,h,hv e h]

theorem update_empty (w : Wiring X E) (F : Gate.State → Gate.State) (s : Config X E) :
    w.update ∅ F s = s := by
  apply update_eq <;> simp

theorem off_src (s : Config X E) (F : Gate.State → Gate.State) {i : X}
    (hx : ¬onPort w.src S i) : (w.update S F s).1.1 i = s.1.1 i := by
  simp only [update,write_off hx]

theorem off_dst (s : Config X E) (F : Gate.State → Gate.State) {i : X}
    (hx : ¬onPort w.dst S i) : (w.update S F s).1.2 i = s.1.2 i := by
  simp only [update,write_off hx]

theorem Matching.inverse (hm : w.Matching S) (hinv : Function.LeftInverse B F)
    (s : Config X E) : w.update S B (w.update S F s) = s := by
  apply update_eq
  · intro e he
    rw [hm.get_update s F he,hinv]
  · intro i hi; exact (off_src s F hi).symm
  · intro i hi; exact (off_dst s F hi).symm
  · intro e he; simp [update,he]
  · intro e he; simp [update,he]

theorem Matching.mono (hm : w.Matching S) (hr : R ⊆ S) : w.Matching R :=
  ⟨hm.1.mono hr,hm.2.mono hr⟩

theorem port_sep (hs : (S ∪ R).InjOn v) (hd : Disjoint S R) (he : e ∈ R) :
    ¬onPort v S (v e) := by
  rintro ⟨i,hi,h⟩
  have a := hs (Set.mem_union_left _ hi) (Set.mem_union_right _ he) h
  exact Set.disjoint_left.mp hd hi (a.symm ▸ he)

theorem Matching.other (hm : w.Matching (S ∪ R)) (hd : Disjoint S R) (s : Config X E)
    (F : Gate.State → Gate.State) (he : e ∈ R) :
    w.get (w.update S F s) e = w.get s e := by
  have hx := port_sep hm.1 hd he
  have hy := port_sep hm.2 hd he
  have h : e ∉ S := fun ha => Set.disjoint_left.mp hd ha he
  simp only [get, update, h,ite_false,
    write_off hx,write_off hy]

theorem Matching.combine (hm : w.Matching (S ∪ R)) (hd : Disjoint S R) (s : Config X E)
    (F : Gate.State → Gate.State) :
    w.update R F (w.update S F s) = w.update (S ∪ R) F s := by
  have ml : w.Matching S := hm.mono Set.subset_union_left
  have mr : w.Matching R := hm.mono Set.subset_union_right
  have rev : w.Matching (R ∪ S) := by rw [Set.union_comm]; exact hm
  symm
  apply update_eq
  · rintro e (he|he)
    · rw [rev.other hd.symm _ _ he,ml.get_update _ _ he]
    · rw [mr.get_update _ _ he,hm.other hd _ _ he]
  · intro i hi
    have h : ¬onPort w.src R i := fun ⟨e,he,eq⟩ => hi ⟨e,Or.inr he,eq⟩
    have h' : ¬onPort w.src S i := fun ⟨e,he,eq⟩ => hi ⟨e,Or.inl he,eq⟩
    rw [off_src _ _ h,off_src _ _ h']
  · intro i hi
    have h : ¬onPort w.dst R i := fun ⟨e,he,eq⟩ => hi ⟨e,Or.inr he,eq⟩
    have h' : ¬onPort w.dst S i := fun ⟨e,he,eq⟩ => hi ⟨e,Or.inl he,eq⟩
    rw [off_dst _ _ h,off_dst _ _ h']
  · intro e he
    simp only [Set.mem_union,not_or] at he
    simp [update,he]
  · intro e he
    simp only [Set.mem_union,not_or] at he
    simp [update,he]

theorem singleton (w : Wiring X E) (e : E) : w.Matching {e} :=
  ⟨Set.injOn_singleton _ _,Set.injOn_singleton _ _⟩

@[fun_prop] theorem measurable_get (w : Wiring X E) (e : E) :
    Measurable (fun s => w.get s e) := by unfold get; fun_prop

theorem measurable_update (w : Wiring X E) (S : Set E) (hF : Measurable F) :
    Measurable (w.update S F) := by
  unfold update
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_) <;>
    apply Measurable.of_eval <;> intro i
  · by_cases h : onPort w.src S i <;> simp only [write,h,dite_true,dite_false] <;> fun_prop
  · by_cases h : onPort w.dst S i <;> simp only [write,h,dite_true,dite_false] <;> fun_prop
  · by_cases h : i ∈ S <;> simp only [h,ite_true,ite_false] <;> fun_prop
  · by_cases h : i ∈ S <;> simp only [h,ite_true,ite_false] <;> fun_prop

end Wiring

end PureHeat
