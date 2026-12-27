module

public import Heat.SiteBounds
public import Heat.RootLimit

/-! Conditional expectation is continuous at each attainable boundary field, after averaging the common phase. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

open Charges (Lift Wire Gas Edge uniformTime)
open Band Gate
variable {o : Place d} {e : Edge d}

variable {z : Input d}

variable {y : Row d} {S : Events d} {F : Gate.State → Gate.State}

variable {q : ℝ} {p : Place d → ℝ}

def average (T : ℝ) (f : Reading d) (o : Place d) :=
  ∫ r, (∫ z, f o r z ∂rand T d) ∂uniformTime

structure LocalTest (T : ℝ) (f : Reading d) : Prop where
  measurable : ∀ o, Measurable (Function.uncurry (f o))
  bound : ∀ x : Relative d, ∃ A : Input d → ℝ, Integrable A (rand T d) ∧
    ∀ᶠ o in approach x, ∀ r z, safe z.1 → |f o r z| ≤ A z
  pointwise : ∀ x : Relative d, ∀ᵐ r ∂uniformTime, ∀ z : Input d, safe z.1 →
    Converges x (fun o => f o r z)

variable {f : Reading d}

theorem LocalTest.limit (p : LocalTest T f) (ht : 0 < T) :
    HasBoundary (average T f) := by
  have := prob_eq (Sites d) (Edge d) ht
  intro x
  rcases eq_or_neBot (approach x) with h|h
  · exact ⟨0,h.symm ▸ tendsto_bot⟩
  obtain ⟨A,g,b⟩ := p.bound x
  let Y := fun r z => limUnder (approach x) (fun o => f o r z)
  refine ⟨∫ r, (∫ z, Y r z ∂rand T d) ∂uniformTime,?_⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => ∫ z, A z ∂rand T d) (Eventually.of_forall fun o =>
      ((p.measurable o).stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [b] with o a
    refine ae_of_all _ fun r => norm_integral_le_of_norm_le g ?_
    filter_upwards [sae (X:=Sites d) (d:=d) ht] with z h
    rw [Real.norm_eq_abs]
    exact a r z h
  filter_upwards [p.pointwise x] with r k
  refine tendsto_integral_filter_of_dominated_convergence A
    (Eventually.of_forall fun o =>
      (Process.slice_meas (p.measurable o) r).aestronglyMeasurable) ?_ g ?_
  · filter_upwards [b] with o a
    filter_upwards [sae (X:=Sites d) (d:=d) ht] with z h
    rw [Real.norm_eq_abs]
    exact a r z h
  filter_upwards [sae (X:=Sites d) (d:=d) ht] with z hz
  obtain ⟨c,w⟩ := k z hz
  unfold Y
  rw [w.limUnder_eq]
  exact w

end PureHeat.Spatial
