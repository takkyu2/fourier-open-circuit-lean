module

public import Heat.BareSection
public import Heat.Cool

/-! Every regular state admits a positive-measure fresh strip with no transfer. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

/-- A return to the incoming cell occupies a positive interval of the fresh tape. -/
theorem unchanged {P : ℝ → Prop} (h : ∀ᵐ q ∂coin, P q)
    (w : Wiring X E) (e : E) (g : safe x) :
    ∃ q, P q ∧ (scatter (w.get (put false e x q) e)).1 = (w.get x e).1 := by
  obtain ⟨c,hc⟩ := (g.edge w e).regular
  let d := {c with k := c.j}
  have hd : patch d (w.get x e).1 := ⟨hc.1.1,hc.1.1,hc.1.2.2⟩
  let A := Gate.segment d.r d.N d.j d.k
  have i : A ⊆ Gate.unit := hd.row.inside hd.2.1
  have p : coin A ≠ 0 := by
    rw [coin,Measure.restrict_apply (show MeasurableSet A from measurableSet_Ioo),Set.inter_eq_self_of_subset_left i]
    unfold A
    rw [d.segment_eq]
    exact (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.2
      (lt_add_of_pos_right d.a hd.width.1))).ne'
  have j : coin.restrict A ≠ 0 := fun eq => p (by rw [← Measure.restrict_apply_univ,eq];rfl)
  have : NeZero (coin.restrict A) := ⟨j⟩
  obtain ⟨q,hq,u⟩ := ((ae_restrict_of_ae (s:=A) h).and
    (ae_restrict_mem (μ:=coin) (show MeasurableSet A from measurableSet_Ioo))).exists
  have t : w.get (put false e x q) e ∈ tile d := by
    refine ⟨hd,?_,hc.2.2⟩
    simpa only [Wiring.get,put,Bool.false_eq_true,↓reduceIte,Function.update_self] using
      (show q ∈ Gate.segment d.r d.N d.j d.k from u)
  refine ⟨q,hq,?_⟩
  rw [scatter_tile t]
  simp [Code.act,Code.hit,Code.d,Grid.delta,d,Wiring.get]

end PureHeat.Ergodic
