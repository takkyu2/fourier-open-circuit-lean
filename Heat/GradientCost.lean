module

public import Heat.PressureVariance

/-! Controlling the squared oscillation on any set of distinct translates. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice Real Classical
variable {d N : ℕ} {l : Size d} {r : Fin N → SitesOf l}

def rowCost {X : Type*} (b : Moves X d) (x y : X → ℝ) (i : X) :=
  ∑ j, (gap i (b j i) x - gap i (b j i) y)^2

theorem rowCost_pos {X : Type*} (b : Moves X d) (x y : X → ℝ) (i : X) :
    0 ≤ rowCost b x y i := sum_nonneg fun _ _ => sq_nonneg _

structure LocalGradient (d : ℕ) where
  eval : (Sites d → ℝ) → ℝ
  cont : Continuous eval
  radius : Finset (Sites d)
  bound : ℝ
  nn : 0 ≤ bound
  variation : ∀ x y, (eval x-eval y)^2 ≤ bound * ∑ v ∈ radius, rowCost (axes d) x y v

variable (F : LocalGradient d)

def LocalGradient.factor (i : SitesOf l) (x : SitesOf l → ℝ) := F.eval (relativeTo l i x)
def LocalGradient.price := F.bound * F.radius.card

theorem row_lift (i : SitesOf l) (x y : SitesOf l → ℝ) (v : Sites d) :
    rowCost (axes d) (relativeTo l i x) (relativeTo l i y) v =
      rowCost (geometry l) x y (recenter l i v) := by
  unfold rowCost
  refine sum_congr rfl fun j _ => ?_
  simp only [gap,relativeTo,centered,Function.comp_apply,cover_shift l i j v]
  ring

theorem distinct_cost (p : Function.Injective r) (x y : SitesOf l → ℝ) (v : Sites d) :
    (∑ n, rowCost (geometry l) x y (recenter l (r n) v)) ≤ cost (geometry l) x y := by
  let g := fun n => recenter l (r n) v
  have e : Function.Injective g := fun _ _ h => p (add_left_cancel h)
  have a := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image g))
    (f:=rowCost (geometry l) x y) (fun _ _ _ => rowCost_pos _ _ _ _)
  rw [sum_image e.injOn] at a
  exact a


namespace LocalGradient

theorem many_cost (p : Function.Injective r) (x y : SitesOf l → ℝ) :
    (∑ n, (F.factor (r n) x - F.factor (r n) y)^2) ≤ F.price * cost (geometry l) x y := by
  have k (n) (_ : n ∈ univ) := F.variation (relativeTo l (r n) x) (relativeTo l (r n) y)
  refine (sum_le_sum k).trans ?_
  simp only [row_lift]
  rw [← Finset.mul_sum,sum_comm,price,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ F.nn
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=F.radius) (fun v _ => distinct_cost p x y v))

def avgAt (l : Size d) :=
  ∫ x, F.eval (centered (x.1 ∘ reduce l)) ∂angles l

def block (r : Fin N → SitesOf l) (x : SitesOf l → ℝ) :=
  ∑ n, (F.factor (r n) x - F.avgAt l)

theorem cont_factor (i : SitesOf l) : Continuous (F.factor i) :=
  F.cont.comp (continuous_pi fun v =>
    (continuous_apply (recenter l i v)).sub (continuous_apply (recenter l i 0)))

theorem cont_block (r : Fin N → SitesOf l) : Continuous (F.block r) :=
  continuous_finsetSum _ fun n _ => (F.cont_factor (r n)).sub continuous_const

theorem block_move (r : Fin N → SitesOf l) (x : SitesOf l → ℝ) (u : ℝ) :
    F.block r (move 0 u x) = F.block r x := by
  simp only [block,factor,relative_move]

theorem block_curvature (p : Function.Injective r) :
    curvature (regularized (geometry l) 0) (F.block r) ((N:ℝ)*F.price) := by
  apply anchored_curvature
  intro x y s
  have k := F.nn
  have b : 0 ≤ cost (geometry l) x y := sum_nonneg (fun i _ => rowCost_pos _ _ _ i)
  have a := sub_sum_cost (F:=fun n => F.factor (r n) x - F.avgAt l)
    (G:=fun n => F.factor (r n) y - F.avgAt l) univ (B:=F.price) s b
    (by unfold price;positivity) (by simpa only [sub_sub_sub_cancel_right] using F.many_cost p x y)
  simpa only [block,card_univ,Fintype.card_fin] using a

theorem block_zero (r : Fin N → SitesOf l) :
    mean (regularized (geometry l) 0) (F.block r) = 0 := by
  have := prob_angles l
  rw [← angular_reg l _ (F.block_move r)]
  simp only [block,factor]
  rw [integral_finsetSum univ (f:=fun n (x : Heights (geometry l)) =>
    F.eval (relativeTo l (r n) x.1)-F.avgAt l) (fun n _ =>
    (root_int l (r n) F.cont).sub (integrable_const (F.avgAt l)))]
  refine sum_eq_zero fun n _ => ?_
  rw [integral_sub (root_int l (r n) F.cont) (integrable_const _),root_mean]
  simp [avgAt]

theorem block_bound (p : Function.Injective r) (k : 0 < N) :
    (∫ x, (F.block r x.1)^2 ∂angles l) ≤ (N:ℝ)*(8*exp F.price) := by
  rw [angular_reg l (fun x => (F.block r x)^2) (by intros;rw [F.block_move])]
  exact block_ms (regularized_law l.L _) (F.cont_block r) (by positivity : (0:ℝ) < N)
    (F.block_curvature p) (F.block_zero r)

end LocalGradient

end PureHeat.PL
