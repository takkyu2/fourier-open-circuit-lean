module

public import Heat.Cool
public import Heat.OneTape

/-! On the zero-transfer branch one scatter can be deleted. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product Gibbs
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

theorem write_right (v : E → X) (p : X → ℝ) {f : E → ℝ} (h : f e = p (v e)) :
    write v {e} f p = p := by
  ext i
  by_cases a : onPort v {e} i
  · obtain ⟨k,r,b⟩ := a
    rw [Set.mem_singleton_iff] at r
    subst k i
    exact (write_used (Set.injOn_singleton v e) f p (Set.mem_singleton e)).trans h
  · exact write_off a ..

theorem keep_single (h : (scatter (w.get x e)).1 = (w.get x e).1) :
    (post w {e} x).1 = x.1 := by
  exact Prod.ext
    (write_right w.src x.1.1 (e:=e) (f:=fun k => (scatter (w.get x k)).1.1) (congrArg Prod.fst h))
    (write_right w.dst x.1.2 (e:=e) (f:=fun k => (scatter (w.get x k)).1.2) (congrArg Prod.snd h))

theorem keep_batch {q : ℝ} (hm : w.Matching S) (he : e ∈ S)
    (h : (scatter (w.get (put false e x q) e)).1 = (w.get x e).1) :
    (post w S (put false e x q)).1 = (post w (S \ {e}) x).1 := by
  have m : w.Matching ({e} ∪ (S \ {e})) := by
    rwa [Set.singleton_union,Set.insert_sdiff_singleton,Set.insert_eq_of_mem he]
  let y := post w {e} (put false e x q)
  have p : y.1 = x.1 := keep_single h
  have k (v : E → X) (c : State → ℝ) (z : X → ℝ) :
      write v (S \ {e}) (fun f => c (scatter (w.get y f))) z =
        write v (S \ {e}) (fun f => c (scatter (w.get x f))) z := by
    ext i
    simp only [write]
    split
    next a =>
      have r : a.choose ≠ e := a.choose_spec.1.2
      have t : w.get y a.choose = w.get x a.choose := by
        simp only [Wiring.get,p]
        simp only [y,post,Wiring.update,put,ite_eq_right
          (show a.choose ∉ ({e} : Set E) from r),Bool.false_eq_true,↓reduceIte,
          Function.update_of_ne r]
      rw [t]
    rfl
  have d : Disjoint ({e} : Set E) (S \ {e}) := Set.disjoint_sdiff_right
  have j := m.combine d (put false e x q) scatter
  rw [Set.singleton_union,Set.insert_sdiff_singleton,Set.insert_eq_of_mem he] at j
  unfold post
  rw [← j]
  change (post w (S \ {e}) y).1 = _
  simp only [post,Wiring.update,p]
  exact Prod.ext (k _ (fun z => z.1.1) _) (k _ (fun z => z.1.2) _)

end PureHeat.Ergodic
