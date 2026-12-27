module

public import Heat.Tent

/-! Triangular tests of any linear observable of an even log-concave density. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


variable {X : Type*} {w : (X → ℝ) → ℝ} {k : ℝ}

def stripe (w : (X → ℝ) → ℝ) (D : (X → ℝ) →L[ℝ] ℝ) (k t : ℝ) (x : X → ℝ) :=
  w x * tent k (D x - t)

theorem stripe_den (h : Law w) (D : (X → ℝ) →L[ℝ] ℝ) (hk : 0 ≤ k) (t : ℝ) :
    Density (stripe w D k t) := by
  refine ⟨h.cont.mul (by unfold tent;fun_prop),fun x => mul_nonneg (h.nn x) (tent_nn ..),
    h.compact.mul_right (f':=fun x => tent k (D x-t)),?_⟩
  have e : {x | 0 < stripe w D k t x} = {x | 0 < w x} ∩ {x | 0 < tent k (D x - t)} := by
    ext x
    simp only [stripe,Set.mem_ofPred,Set.mem_inter_iff,mul_pos_iff,not_lt.mpr (h.nn x),
      false_and,or_false]
  rw [e]
  refine h.shape.inter ?_
  intro x hx y hy r s hr hs u
  change 0 < tent k (D x - t) at hx
  change 0 < tent k (D y - t) at hy
  change 0 < tent k (D _ - t)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    show r*D x + s*D y - t = r*(D x-t) + s*(D y-t) by linarith [congrArg (· * t) u]]
  refine lt_of_lt_of_le ?_ (tent_convex hk hx hy hr hs u)
  rcases hr.eq_or_lt with v|v
  · rw [← v,zero_mul,zero_add];exact mul_pos (by linarith) hy
  · exact add_pos_of_pos_of_nonneg (mul_pos v hx) (mul_nonneg hs hy.le)

variable [Fintype X]

theorem stripe_mid (h : Law w) (g : Factor w) (D : (X → ℝ) →L[ℝ] ℝ) (hk : 0 ≤ k) (t s : ℝ) :
    mean w (fun x => tent k (D x-t)) * mean w (fun x => tent k (D x-s)) ≤
      mean w (fun x => tent k (D x-(t+s)/2)) ^ 2 := by
  rw [mean,mean,mean,div_mul_div_comm,div_pow,← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine leindler X (stripe_den h D hk t) (stripe_den h D hk s)
    (stripe_den h D hk ((t+s)/2)) ?_
  intro x y
  change stripe w D k t x * stripe w D k s y ≤ stripe w D k ((t+s)/2) (half x y) ^ 2
  rw [stripe,stripe,stripe,mul_pow,mul_mul_mul_comm]
  refine mul_le_mul (g.mid ..) ?_ (mul_nonneg (tent_nn ..) (tent_nn ..)) (sq_nonneg _)
  rw [show D (half x y) - (t+s)/2 = (D x-t+(D y-s))/2 by
    simp only [half,map_smul,map_add,smul_eq_mul];ring]
  exact tent_mid hk ..

theorem stripe_even (g : Factor w) (D : (X → ℝ) →L[ℝ] ℝ) (k t : ℝ) :
    mean w (fun x => tent k (D x- -t)) = mean w (fun x => tent k (D x-t)) := by
  have d : (fun x => w x * tent k (D x - -t)) = (fun x => w (-x) * tent k (D (-x)-t)) := by
    ext x
    rw [g.even,map_neg,show -D x-t= -(D x - -t) by ring]
    simp only [tent,abs_neg]
  rw [mean,mean,d]
  exact congrArg (· / Z w) (integral_neg_eq_self (fun x => w x * tent k (D x-t)) _)

end PureHeat.PL
