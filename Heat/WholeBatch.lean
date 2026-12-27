module

public import Heat.BareSection
public import Heat.Cool

/-! Recover a countable simultaneous scatter by finite products and L¹ convergence. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product Gibbs
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F G : Config X E → ℝ}

theorem finite_batch (ht : 0 < T) (hm : w.Matching S)
    (k : ∀ e ∈ S, F =ᵐ[eqLaw X E T] (F ∘ post w {e}))
    (A : Finset E) (h : (A : Set E) ⊆ S) :
    F =ᵐ[eqLaw X E T] (F ∘ post w A) := by
  induction A using Finset.induction_on with
  | empty => exact ae_of_all _ fun x => by simp [post,update_empty]
  | @insert e A he ih =>
    have s : (A : Set E) ⊆ S := fun _ i => h (mem_insert_of_mem i)
    filter_upwards [k e (h (mem_insert_self ..)),(post_mp ht (w.singleton e)).quasiMeasurePreserving.ae
      (ih s)] with x p q
    have u := hm.mono h
    rw [coe_insert,← Set.singleton_union] at u ⊢
    exact p.trans (q.trans (congrArg F (u.combine (Set.disjoint_singleton_left.mpr he) x scatter)))

theorem whole_batch (ht : 0 < T) (hm : w.Matching S)
    (k : ∀ e ∈ S, F =ᵐ[eqLaw X E T] (F ∘ post w {e}))
    (m : Measurable F) (i : Integrable F (eqLaw X E T)) :
    F =ᵐ[eqLaw X E T] (F ∘ post w S) := by
  have := prob_eq X E ht
  obtain ⟨s,hs⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset E))
  have t := coupling m i (post_mp ht hm)
    (fun n => post_mp ht (hm.mono (sub_approx S (s n))))
    (ae_of_all _ fun x => (update_lim hm scatter x).comp hs)
  have h (n : ℕ) : (∫ x, ‖F (post w (approx S (s n)) x) - F (post w S x)‖ ∂eqLaw X E T) =
      ∫ x, ‖F x - F (post w S x)‖ ∂eqLaw X E T := by
    refine integral_congr_ae ?_
    filter_upwards [finite_batch ht hm k _ (sub_approx S (s n))] with x u
    exact congrArg (fun z => ‖z - F (post w S x)‖) u.symm
  simp_rw [h] at t
  have q := ((post_mp ht hm).integrable_comp m.aestronglyMeasurable).mpr i
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (i.sub q).norm).mp
    (tendsto_nhds_unique tendsto_const_nhds t)] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hx)

end PureHeat.Ergodic
