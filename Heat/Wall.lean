module

public import Heat.Factor
public import Heat.Angular

/-! Exact bond weight of the rotor heights and its quantitative midpoint inequality. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real PureHeat.Lattice
variable {x y z : ℝ}

def edge (x : ℝ) := exp 1 * expNegInvGlue (1-(64*x)^2)

theorem edge_cont : Continuous edge :=
  continuous_const.mul ((expNegInvGlue.contDiff (n:=1)).continuous.comp (by fun_prop))

theorem edge_nn (x : ℝ) : 0 ≤ edge x :=
  mul_nonneg (exp_pos _).le (expNegInvGlue.nonneg _)

theorem edge_even (x : ℝ) : edge (-x) = edge x := by simp [edge]

theorem room (p : |x| < 1/64) : 0 < (1/64:ℝ)^2 - x^2 := by
  nlinarith [sq_abs x,abs_nonneg x]

theorem edge_pos (x : ℝ) : 0 < edge x ↔ |x| < 1/64 := by
  rw [edge,mul_pos_iff_of_pos_left (exp_pos _)]
  constructor
  · intro h
    by_contra! p
    exact h.ne' (expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs x]))
  · intro p
    exact expNegInvGlue.pos_of_pos (by nlinarith [room p])

theorem edge_eq (p : |x| < 1/64) : edge x = exp (-wall x) := by
  have g : 0 < 1-(64*x)^2 := by nlinarith [room p]
  have k := room p
  rw [edge,expNegInvGlue,ite_eq_right g.not_ge,← exp_add,wall]
  congr 1
  rw [show 1-(64*x)^2 = 4096*((1/64:ℝ)^2-x^2) by ring]
  generalize e : (1/64:ℝ)^2-x^2 = r at *
  field_simp
  linarith

theorem edge_le (x : ℝ) : edge x ≤ 1 := by
  rcases (edge_nn x).eq_or_lt with h|h
  · rw [← h];norm_num
  · have p := (edge_pos x).mp h
    rw [edge_eq p,exp_le_one_iff]
    exact neg_nonpos.mpr (wall_pos p)

theorem edge_big (h : |x| ≤ 1/128) : exp (-1) ≤ edge x := by
  have r : |x| < 1/64 := by linarith
  rw [edge_eq r,exp_le_exp,neg_le_neg_iff,wall,div_le_iff₀ (room r)]
  nlinarith [abs_nonneg x,sq_abs x]

theorem rational_wall {a b t : ℝ} (h : 0 < t-a) (k : 0 < t-b) (p : 0 < t) :
    b/(t-b) + t/(t-b)^2 * (a-b) ≤ a/(t-a) := by
  have e : a/(t-a) - (b/(t-b) + t/(t-b)^2 * (a-b)) =
      t*(a-b)^2 / ((t-a)*(t-b)^2) := by field_simp;ring
  rw [← sub_nonneg,e]
  positivity

theorem room_both (hx : |x| < 1/64) (hy : |y| < 1/64) : |(x+y)/2| < 1/64 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le x y]

theorem wall_strong (hx : |x| < 1/64) (hy : |y| < 1/64) :
    2*wall ((x+y)/2) + (x-y)^2 ≤ wall x + wall y := by
  let t : ℝ := (1/64)^2
  let m := (x+y)/2
  have r := room (room_both hx hy)
  have a := rational_wall (room hx) r (by norm_num)
  have b := rational_wall (room hy) r (by norm_num)
  have p : 2 ≤ t/(t-m^2)^2 := by
    rw [le_div_iff₀ (by exact sq_pos_of_pos r)]
    have y : 0 < t-m^2 := r
    have z : t-m^2 ≤ 1/2 := by unfold t; nlinarith [sq_nonneg m]
    rw [sq (t-m^2),← mul_assoc]
    exact (mul_le_of_le_one_left y.le ((le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp z)).trans (sub_le_self _ (sq_nonneg _))
  have w := mul_le_mul_of_nonneg_right p (sq_nonneg (x-y))
  unfold t m at w
  unfold wall
  linarith

theorem edge_est (x y : ℝ) :
    edge x * edge y * exp ((x-y)^2) ≤ edge ((x+y)/2)^2 := by
  rcases (edge_nn x).eq_or_lt with a|a
  · rw [← a,zero_mul,zero_mul];exact sq_nonneg _
  rcases (edge_nn y).eq_or_lt with b|b
  · rw [← b,mul_zero,zero_mul];exact sq_nonneg _
  have h := (edge_pos _).mp a
  have k := (edge_pos _).mp b
  rw [edge_eq h,edge_eq k,edge_eq (room_both h k),sq (exp _),← exp_add,← exp_add,
    ← exp_add,exp_le_exp]
  linarith [wall_strong h k]

end PureHeat.PL
