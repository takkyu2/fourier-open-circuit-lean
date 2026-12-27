module

public import Heat.Constrain

/-! Height constraints in any order admitting short successive steps. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real
variable {X : Type*} {w v : (X → ℝ) → ℝ} {S R : Finset X} {n : ℕ}

/-- A small window on every site in a set. -/
def fence (S : Finset X) (x : X → ℝ) := ∏ i ∈ S, tent 512 (x i)

theorem factor_fence (S : Finset X) : Factor (fence S) :=
  Factor.product S (u:=fun i x => tent 512 (x i)) (fun i _ => tent_factor (by norm_num) i)

theorem fence_small {x : X → ℝ} (h : 0 < fence S x) {i : X} (hi : i ∈ S) :
    |x i| < 1/512 := by
  refine tent_range ((tent_nn _ _).lt_of_ne ?_)
  intro e
  exact h.ne' (prod_eq_zero hi e.symm)

def Chain (S : Finset X) (w : (X → ℝ) → ℝ) (n : ℕ) :=
  ∀ R ⊆ S, R ≠ S → ∃ i ∈ S, i ∉ R ∧
    ∀ x, 0 < w x → (∀ j ∈ R, |x j| < 1/512) → |x i| ≤ n+1

theorem Chain.subset (h : Chain S w n) (k : ∀ x, 0 < v x → 0 < w x) : Chain S v n := by
  intro R a b
  obtain ⟨i,c,d,p⟩ := h R a b
  exact ⟨i,c,d,fun x hx => p x (k x hx)⟩

variable [Fintype X]

theorem Chain.restrict (hc : Chain S w n) (hw : Factor w) (h : Law w) :
    Trim w (fun x => w x*fence S x) (S.card*logCost n) := by
  classical
  have b (R : Finset X) : Law (fun x => w x*fence R x) :=
    hw.attach (factor_fence R) h
  let good (R : Finset X) := R ⊆ S ∧
    Z w ≤ Z (fun x => w x*fence R x) * exp (R.card*logCost n)
  have u : (∅ : Finset X) ∈ S.powerset.filter good :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [good,fence]⟩
  obtain ⟨R,hR,r⟩ := exists_max_image (S.powerset.filter good) Finset.card ⟨_,u⟩
  obtain ⟨a,p⟩ := (mem_filter.mp hR).2
  suffices R = S by
    subst R
    exact ⟨fun x => mul_le_of_le_one_right (hw.nn x) ((factor_fence S).small x),p⟩
  by_contra e
  obtain ⟨i,hi,j,f⟩ := hc R a e
  have t : insert i R ⊆ S := insert_subset hi a
  have d : ∀ x, 0 < w x * fence R x → |x i| ≤ n+1 := by
    intro x hx
    have y := pos_of_mul_pos_left hx ((factor_fence R).nn x)
    have z := pos_of_mul_pos_right hx (hw.nn x)
    exact f x y (fun _ hm => fence_small z hm)
  have g := constrain (b R) (hw.mul (factor_fence R)) i n d
  have l : good (insert i R) := by
    refine ⟨t,p.trans ?_⟩
    have eq : (fun x => w x * fence (insert i R) x) =
        fun x => w x * fence R x * tent 512 (x i) := by
      ext x
      rw [fence,fence,prod_insert j]
      ring
    rw [eq,card_insert_of_notMem j,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,
      mul_comm (exp _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right g (exp_pos _).le
  have z := r (insert i R) (mem_filter.mpr ⟨mem_powerset.mpr t,l⟩)
  rw [card_insert_of_notMem j] at z
  omega

theorem Trim.trans {B D : ℝ} {z : (X → ℝ) → ℝ}
    (h : Trim w v B) (g : Trim v z D) : Trim w z (B+D) := by
  refine ⟨fun x => (g.dom x).trans (h.dom x),h.loss.trans ?_⟩
  rw [add_comm B D,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right g.loss (exp_pos _).le

theorem many {I : Type*} {s : I → Finset X} {b : I → ℕ} (hw : Factor w) (h : Law w)
    (c : ∀ i, Chain (s i) w (b i)) (L : Finset I) :
    Trim w (fun x => w x * ∏ i ∈ L, fence (s i) x)
      (∑ i ∈ L, ((s i).card:ℝ)*logCost (b i)) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty,mul_one];exact ⟨fun _ => le_rfl,by simp⟩
  | @insert i L hi ih =>
    let p := fun x => ∏ j ∈ L, fence (s j) x
    have k : Factor p := Factor.product L (u:=fun j => fence (s j)) (fun j _ => factor_fence _)
    have y : Chain (s i) (fun x => w x * p x) (b i) :=
      (c i).subset fun x hx => pos_of_mul_pos_left hx (k.nn x)
    have t := ih.trans (y.restrict (hw.mul k) (hw.attach k h))
    rw [sum_insert hi,add_comm]
    have e : (fun x => w x * ∏ j ∈ insert i L, fence (s j) x) =
        fun x => (w x * p x) * fence (s i) x := by
      ext x
      unfold p
      rw [prod_insert hi]
      ring
    rw [e]
    exact t

end PureHeat.PL
