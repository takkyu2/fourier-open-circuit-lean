module

public import Heat.Parallel

/-! One invariant full-measure set suffices simultaneously for all matchings. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

open Gate Wiring Classical
variable {X E : Type*}

variable {w : Wiring X E} {S : Set E} {s : Config X E}

theorem safe.edge (h : safe s) (w : Wiring X E) (e : E) : clean (w.get s e) :=
  ⟨h.1 _ _,(h.2.1 e).1,(h.2.2 e).1,(h.2.1 e).2,(h.2.2 e).2⟩

theorem safe.step (h : safe s) (hm : w.Matching S) {F : Gate.State → Gate.State}
    (hc : ∀ z, clean z → clean (F z))
    (hr : ∀ z, (F z).1.1 - z.1.1 ∈ rationals ∧ (F z).1.2 - z.1.2 ∈ rationals) :
    safe (w.update S F s) := by
  let t := w.update S F s
  have ha (e) (he : e ∈ S) : clean (w.get t e) := by
    unfold t; rw [hm.get_update s F he]; exact hc _ (h.edge w e)
  have hb (e) (he : e ∈ S) :
      t.1.1 (w.src e) - s.1.1 (w.src e) ∈ rationals ∧
      t.1.2 (w.dst e) - s.1.2 (w.dst e) ∈ rationals := by
    have b := hr (w.get s e)
    rw [← hm.get_update s F he] at b
    exact b
  refine ⟨?_,?_,?_⟩
  · intro i j
    have h₀ := h.1 i j
    have hx : 0 < t.1.1 i ∧ Irrational (t.1.1 i) ∧ t.1.1 i - s.1.1 i ∈ rationals := by
      by_cases e : onPort w.src S i
      · obtain ⟨e,he,rfl⟩ := e
        exact ⟨(ha e he).1.1,(ha e he).1.2.2.1,(hb e he).1⟩
      · unfold t; rw [off_src _ _ e,sub_self]
        exact ⟨h₀.1,h₀.2.2.1,rationals.zero_mem⟩
    have hy : 0 < t.1.2 j ∧ Irrational (t.1.2 j) ∧ t.1.2 j - s.1.2 j ∈ rationals := by
      by_cases e : onPort w.dst S j
      · obtain ⟨e,he,rfl⟩ := e
        exact ⟨(ha e he).1.2.1,(ha e he).1.2.2.2.1,(hb e he).2⟩
      · unfold t; rw [off_dst _ _ e,sub_self]
        exact ⟨h₀.2.1,h₀.2.2.2.1,rationals.zero_mem⟩
    refine ⟨hx.1,hy.1,hx.2.1,hy.2.1,?_⟩
    change Irrational (t.1.1 i + t.1.2 j)
    have H : Irrational (s.1.1 i + s.1.2 j) := h₀.2.2.2.2
    convert shift_irr H (rationals.add_mem hx.2.2 hy.2.2) using 1
    ring
  · intro e
    by_cases he : e ∈ S
    · exact ⟨(ha e he).2.1,(ha e he).2.2.2.1⟩
    · simpa only [update,he,ite_false] using h.2.1 e
  · intro e
    by_cases he : e ∈ S
    · exact ⟨(ha e he).2.2.1,(ha e he).2.2.2.2⟩
    · simpa only [update,he,ite_false] using h.2.2 e

theorem safe.forward (h : safe s) (hm : w.Matching S) : safe (w.update S scatter s) :=
  h.step hm (fun _ a => a.scatter_clean) scatter_shift

theorem safe.reverse (h : safe s) (hm : w.Matching S) : safe (w.update S backward s) :=
  h.step hm (fun _ a => a.backward_clean) (fun z => scatter_shift (flip z))

end PureHeat
