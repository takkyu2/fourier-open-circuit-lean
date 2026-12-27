module

public import Heat.LocalVariance

/-! Products and coordinate probes retain a bounded gradient cost. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

open PL

def unitGrad (d : ℕ) : LocalGradient d where
  eval _ := 1
  cont := continuous_const
  radius := ∅
  bound := 0
  nn := le_rfl
  variation _ _ := by simp

def byEdge (v : Sites d) (j : Fin d) : LocalGradient d where
  eval x := PL.Probe.clip (PL.gap v (axes d j v) x)
  cont := by unfold PL.Probe.clip PL.gap;fun_prop
  radius := {v}
  bound := 1
  nn := zero_le_one
  variation x y := by
    simp only [sum_singleton,one_mul,PL.rowCost]
    exact (sq_le_sq.mpr (PL.Probe.clip_near _ _)).trans
      (single_le_sum (f:=fun k => (gap v (axes d k v) x - gap v (axes d k v) y)^2)
        (fun k _ => sq_nonneg _) (mem_univ j))

def gradScale (c : ℝ) (F : LocalGradient d) : LocalGradient d where
  eval x := c * F.eval x
  cont := continuous_const.mul F.cont
  radius := F.radius
  bound := c^2 * F.bound
  nn := mul_nonneg (sq_nonneg _) F.nn
  variation x y := by
    rw [← mul_sub,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (F.variation _ _) (sq_nonneg _)

def SmallG (F : LocalGradient d) := ∀ x, |F.eval x| ≤ 1

theorem prod_small {a b : ℝ} (p : |a| ≤ 1) (q : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) q).trans p

theorem prod_shift {a b c d : ℝ} (p : |a| ≤ 1) (q : |b| ≤ 1) :
    |c*a-b*d| ≤ |c-b|+|a-d| := by
  rw [show c*a-b*d=(c-b)*a+(a-d)*b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) p)
    (mul_le_of_le_one_right (abs_nonneg _) q)

def gradMul {F G : LocalGradient d} (p : SmallG F) (q : SmallG G) : LocalGradient d where
  eval x := F.eval x * G.eval x
  cont := F.cont.mul G.cont
  radius := F.radius ∪ G.radius
  bound := 2 * (F.bound+G.bound)
  nn := mul_nonneg (by norm_num) (add_nonneg F.nn G.nn)
  variation x y := by
    have a := F.variation x y
    have b := G.variation x y
    let K := ∑ v ∈ F.radius ∪ G.radius, rowCost (axes d) x y v
    have r : (F.eval x-F.eval y)^2 ≤ F.bound*K :=
      a.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg subset_union_left
          (fun _ _ _ => rowCost_pos ..)) F.nn)
    have s : (G.eval x-G.eval y)^2 ≤ G.bound*K :=
      b.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg subset_union_right
          (fun _ _ _ => rowCost_pos ..)) G.nn)
    let X := F.eval x-F.eval y
    let Y := G.eval x-G.eval y
    have t := prod_shift (q x) (p y)
      (c:=F.eval x) (d:=G.eval y)
    apply (sq_le_sq.mpr (t.trans (le_abs_self _))).trans
    rw [mul_assoc,add_mul]
    nlinarith [sq_abs X,sq_abs Y,sq_nonneg (|X|-|Y|)]

end PureHeat.Charges
