module

public import Heat.Wave

/-! Exact exponential compensation and a uniform bound on the Fourier error. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Classical
variable {d : ℕ} {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)} {t u : ℝ}
  {x y : Sites d} {k : ℤ}

open Real
variable {ξ : Space d} {R : ℝ}

theorem exp_dev {u A : ℝ} (ha : 0 ≤ A) (hu : u ≤ A) : |1-exp u| ≤ exp A * |u| := by
  by_cases h : 0 ≤ u
  · rw [abs_of_nonpos (sub_nonpos.mpr (one_le_exp h)),abs_of_nonneg h]
    have g := mul_le_mul_of_nonneg_left (add_one_le_exp (-u)) (exp_pos u).le
    rw [← exp_add,add_neg_cancel,exp_zero] at g
    linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (le_of_not_ge h))),
      abs_of_neg (lt_of_not_ge h)]
    nlinarith [add_one_le_exp u,one_le_exp ha]

variable [NeZero d] {w : Ancestry d}

theorem Walk.exponents (hw : Walk a t x k w) (hd : dimensions d) (ha : short (axes d) a)
    (hr : Regular R ξ) :
    let n := age a t x k
    w.all (fun z => |exponent ξ R k z.2 - n*expense ξ R| ≤
      (|a z.1 - a x| + 5)*expense ξ R ∧
      exponent ξ R k z.2 - n*expense ξ R ≤ (3*n + 2)*expense ξ R) := by
  dsimp only
  refine Tree.all_imp (hw.count_info hd ha) fun z h => ?_
  constructor
  · unfold exponent expense
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => ?_
    rw [← sub_mul,abs_mul,abs_of_nonneg (cost_pos (hr i))]
    exact mul_le_mul_of_nonneg_right (h i).1 (cost_pos (hr i))
  · refine le_trans (sub_le_self _ (mul_nonneg hw.age_nonneg hr.nonneg)) ?_
    unfold exponent expense
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (h i).2) (cost_pos (hr i))

def waveError (n c : ℝ) := exp ((3*n+2)*c)*c*(2*sqrt n + 5)

theorem Walk.error (hw : Walk a t x k w) (hd : dimensions d) (ha : short (axes d) a)
    (hr : Regular R ξ) (θ : ℝ) :
    let n := age a t x k
    |w.val (fun z => Fourier ξ R θ z.1) - exp (-(n*expense ξ R))*Fourier ξ R θ x| ≤
      waveError n (expense ξ R) := by
  let n := age a t x k
  let c := expense ξ R
  let M := exp ((3*n+2)*c)
  have hc : 0 ≤ c := hr.nonneg
  have hn : 0 ≤ n := hw.age_nonneg
  have hm : 0 ≤ M := (exp_pos _).le
  dsimp only
  conv => lhs; arg 1; rhs; rhs; rw [← hw.plane hd hr θ]
  rw [← Tree.mul,← Tree.sub]
  apply le_trans (w.abs_le_val _)
  refine le_trans (Tree.mono (g:=fun z => M*c*(|a z.1-a x|+5)) ?_) ?_
  · refine Tree.all_imp (hw.exponents hd ha hr) fun z h => ?_
    rw [← mul_assoc,← exp_add,add_comm (-(age a t x k * expense ξ R)),← sub_eq_add_neg,
      ← one_sub_mul,abs_mul]
    have f : |Fourier ξ R θ z.1| ≤ 1 := abs_cos_le_one _
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) f)
    have g := exp_dev (by positivity : 0 ≤ (3*n+2)*c) h.2
    apply g.trans
    rw [mul_assoc M,mul_comm c]
    exact mul_le_mul_of_nonneg_left h.1 hm
  · rw [Tree.mul,Tree.add,Tree.const]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hw.mean_height hd ha) _) (mul_nonneg hm hc)

end PureHeat.Lattice
