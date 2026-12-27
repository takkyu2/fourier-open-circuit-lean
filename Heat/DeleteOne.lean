module

public import Heat.StayBranch
public import Heat.KeepBatch

/-! Time invariance implies invariance under every individual active gate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product Gibbs
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F G : Config X E → ℝ}

theorem delete_one (ht : 0 < T) (hm : w.Matching S) (he : e ∈ S)
    (f : Bare T F) (g : Bare T G) (i : F =ᵐ[eqLaw X E T] (G ∘ post w S)) :
    F =ᵐ[eqLaw X E T] (G ∘ post w (S \ {e})) := by
  obtain ⟨p,hp⟩ := f
  obtain ⟨r,hr⟩ := g
  have k : ∀ᵐ z ∂eqLaw X E T, F (z.1,p) = G ((post w S z).1,r) := by
    filter_upwards [hp,i,(post_mp ht hm).quasiMeasurePreserving.ae hr] with z h a b
    exact h.symm.trans (a.trans b)
  have m := hm.mono (show S \ {e} ⊆ S from Set.sdiff_subset)
  filter_upwards [hp,(post_mp ht m).quasiMeasurePreserving.ae hr,
    ae_safe (fun _ => ht), Measure.ae_ae_of_ae_prod
      ((put_mp ht false e).quasiMeasurePreserving.ae k)] with x v z s h
  obtain ⟨q,u,b⟩ := unchanged h w e s
  exact v.trans (u.trans ((congrArg (fun y => G (y,r)) (keep_batch hm he b)).trans z.symm))

theorem separate (ht : 0 < T) (hm : w.Matching S) (he : e ∈ S)
    (f : Bare T F) (g : Bare T G) (i : F =ᵐ[eqLaw X E T] (G ∘ post w S)) :
    F =ᵐ[eqLaw X E T] (F ∘ post w {e}) := by
  have m : w.Matching ({e} ∪ (S \ {e})) := by
    rwa [Set.singleton_union,Set.insert_sdiff_singleton,Set.insert_eq_of_mem he]
  filter_upwards [i,(post_mp ht (w.singleton e)).quasiMeasurePreserving.ae
    (delete_one ht hm he f g i)] with x v z
  have j := m.combine (show Disjoint ({e} : Set E) (S \ {e}) from Set.disjoint_sdiff_right) x scatter
  rw [Set.singleton_union,Set.insert_sdiff_singleton,Set.insert_eq_of_mem he] at j
  exact v.trans ((congrArg G j).symm.trans z.symm)

end PureHeat.Ergodic
