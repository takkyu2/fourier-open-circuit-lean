module

public import Heat.MomentumScreen

/-! The Laplace test set contains every coordinate and is multiplicatively closed. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

def padded (J : Finset (Port X)) (r : Coeff X) : Coeff X :=
  fun i => if i ∈ J then r i else 0

theorem padded_pos (u : ∀ i ∈ J, 0 ≤ r i) (i : Port X) :
    0 ≤ padded J r i := by
  unfold padded
  split
  · exact u _ ‹_›
  exact le_rfl

theorem cyl_pad (h : J ⊆ L) (r : Coeff X) (z : Coeff X) :
    cyl L (padded J r) z = cyl J r z := by
  rw [← cyl_match (r:=padded J r) (q:=r) (J:=J)
    (fun i hi => by simp [padded,hi])]
  exact (prod_subset h (fun i _ p => by simp [padded,p,wave])).symm

theorem cyl_mult (J L : Finset (Port X)) (r q z : Coeff X) :
    cyl (J ∪ L) (padded J r + padded L q) z = cyl J r z * cyl L q z := by
  rw [← cyl_pad (show J ⊆ J ∪ L from subset_union_left) r,
    ← cyl_pad (show L ⊆ J ∪ L from subset_union_right) q]
  unfold cyl
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply,wave,wave,wave,add_mul,neg_add,Real.exp_add]

def ScreenMon (G : C(Screen X,ℝ)) :=
  ∃ J r, (∀ i ∈ J, 0 ≤ r i) ∧
    ∀ {E : Type} (x : Config X E), safe x → G (encode x) = cyl J r (flat x)

theorem ScreenMon.unit (X : Type) : ScreenMon (1 : C(Screen X,ℝ)) :=
  ⟨∅,fun _ => 0,by simp,by intros;simp [cyl]⟩

theorem ScreenMon.mult {P Q : C(Screen X,ℝ)} (a : ScreenMon P) (b : ScreenMon Q) :
    ScreenMon (P*Q) := by
  obtain ⟨J,r,u,h⟩ := a
  obtain ⟨L,q,v,k⟩ := b
  refine ⟨J ∪ L,padded J r + padded L q,fun i _ =>
    add_nonneg (padded_pos u i) (padded_pos v i),?_⟩
  intro E x hx
  rw [ContinuousMap.mul_apply,h x hx,k x hx,cyl_mult]

def window (i : Port X) : C(Screen X,ℝ) :=
  ⟨fun z => (z i : ℝ),continuous_subtype_val.comp (continuous_apply i)⟩

theorem ScreenMon.coord (i : Port X) : ScreenMon (window i) := by
  refine ⟨{i},fun _ => 1,fun _ _ => zero_le_one,?_⟩
  intro E x hx
  simpa [window,cyl] using coord_encode hx i

end PureHeat.Ergodic
