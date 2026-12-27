module

public import Heat.Tent

/-! Logarithmic partition cost of restricting one additional coordinate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real
variable {X : Type*} [Fintype X] {w v f : (X → ℝ) → ℝ} {B C s : ℝ}

theorem peak (h : Law w) (k : Factor w) (i : X) (t : ℝ) :
    Z (shift w i t) ≤ Z (shift w i 0) := by
  have e : Z (shift w i (-t)) = Z (shift w i t) := by
    have d : shift w i (-t) = fun x => shift w i t (-x) := by
      ext x
      rw [shift,shift,k.even,Pi.neg_apply,show -x i -t = -(x i - -t) by ring]
      simp only [tent,abs_neg]
    rw [d,Z,Z]
    exact integral_neg_eq_self _ _
  have p : Z (shift w i t) * Z (shift w i (-t)) ≤ Z (shift w i 0)^2 := by
    refine leindler X (shift_den h i t) (shift_den h i (-t)) (shift_den h i 0) ?_
    intro x y
    rw [shift,shift,shift,sub_zero,mul_pow,mul_mul_mul_comm]
    refine mul_le_mul (k.mid ..) ?_ (mul_nonneg (tent_nn ..) (tent_nn ..)) (sq_nonneg _)
    rw [show half x y i = (x i-t+(y i- -t))/2 by
      simp only [half,Pi.smul_apply,Pi.add_apply,smul_eq_mul];ring]
    exact tent_mid (by norm_num) ..
  rw [e,← sq] at p
  exact le_of_sq_le_sq p (integral_nonneg (shift_den h i 0).nn)

def mesh (n : ℕ) := Finset.Icc (-(1024*(n+1:ℤ))) (1024*(n+1:ℤ))
def logCost (n : ℕ) := log (5000*((n:ℝ)+1))

theorem mesh_size (n : ℕ) : 2*((mesh n).card:ℝ) ≤ exp (logCost n) := by
  have c : (mesh n).card = 2048*n+2049 := by rw [mesh,Int.card_Icc];omega
  rw [logCost,exp_log (by positivity),c]
  push_cast
  linarith

theorem hit (n : ℕ) {x : ℝ} (h : |x| ≤ n+1) :
    ∃ m ∈ mesh n, 1 ≤ 2*tent 512 (x-(m:ℝ)/1024) := by
  let m := ⌊1024*x⌋
  have a : -(1024*(n+1:ℤ)) ≤ m := by
    apply Int.le_floor.mpr
    push_cast
    linarith [abs_le.mp h]
  have b : m ≤ 1024*(n+1:ℤ) := by
    have y : (m:ℝ) ≤ ↑(1024*(n+1:ℤ)) := by
      push_cast
      linarith [Int.floor_le (1024*x),abs_le.mp h]
    exact_mod_cast y
  refine ⟨m,mem_Icc.mpr ⟨a,b⟩,?_⟩
  have p : |x-(m:ℝ)/1024| ≤ 1/1024 := by
    unfold m
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (1024*x),Int.lt_floor_add_one (1024*x)]
  rw [tent]
  linarith [le_max_right (0:ℝ) (1-512*|x-(m:ℝ)/1024|)]

theorem constrain (h : Law w) (k : Factor w) (i : X) (n : ℕ)
    (d : ∀ x, 0 < w x → |x i| ≤ n+1) :
    Z w ≤ Z (fun x => w x*tent 512 (x i)) * exp (logCost n) := by
  let u (m : ℤ) := shift w i ((m:ℝ)/1024)
  have f (m) (_ : m ∈ mesh n) : Integrable (u m) := den_int (shift_den h i _)
  have b (x : X → ℝ) : w x ≤ 2 * (∑ m ∈ mesh n, u m x) := by
    have ge (m) (_ : m ∈ mesh n) : 0 ≤ u m x := (shift_den h i _).nn x
    rcases (h.nn x).eq_or_lt with p|p
    · rw [← p];exact mul_nonneg (by norm_num) (sum_nonneg ge)
    obtain ⟨m,hm,r⟩ := hit n (d x p)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum ge hm) (by norm_num : (0:ℝ) ≤ 2))
    unfold u shift
    linarith [mul_le_mul_of_nonneg_left r p.le]
  have e := integral_mono (den_int h.toDensity) ((integrable_finsetSum (mesh n) f).const_mul _) b
  rw [integral_const_mul,integral_finsetSum _ f] at e
  have t := sum_le_sum (s:=mesh n) (fun m _ => peak h k i ((m:ℝ)/1024))
  rw [sum_const,nsmul_eq_mul] at t
  have y := e.trans (mul_le_mul_of_nonneg_left t (by norm_num))
  rw [← mul_assoc,mul_comm _ (Z (shift _ _ _))] at y
  have z := y.trans (mul_le_mul_of_nonneg_left (mesh_size n)
    (integral_nonneg (shift_den h i 0).nn))
  simpa only [Z,shift,sub_zero] using z

end PureHeat.PL
