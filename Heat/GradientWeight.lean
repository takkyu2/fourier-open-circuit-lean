module

public import Heat.Wall

/-! Strong midpoint bound of the finite-dimensional height density. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open Real PureHeat.Lattice
variable {X : Type*} {d : ℕ} {i j : X} {b : Moves X d} {x y : X → ℝ}

theorem at_half (i : X) (x y : X → ℝ) : half x y i = (x i+y i)/2 := by
  simp [half,div_eq_inv_mul]

theorem gap_half (i j : X) (x y : X → ℝ) :
    gap i j (half x y) = (gap i j x + gap i j y)/2 := by
  simp only [gap,at_half];ring

theorem edge_mid (x y : ℝ) : edge x * edge y ≤ edge ((x+y)/2)^2 :=
  le_trans (le_mul_of_one_le_right (mul_nonneg (edge_nn _) (edge_nn _))
    (one_le_exp_iff.mpr (sq_nonneg _))) (edge_est x y)

theorem edge_factor (i j : X) : Factor (fun x => edge (gap i j x)) := by
  refine ⟨edge_cont.comp (by unfold gap;fun_prop),fun x => edge_nn _,fun x => edge_le _,
    ?_,?_,?_,?_⟩
  · have q := edge_eq (show |(0:ℝ)| < 1/64 by norm_num)
    simpa [gap,wall] using q
  · intro x
    have e : gap i j (-x) = -gap i j x := by simp [gap];ring
    rw [e,edge_even]
  · intro x hx y hy r s hr hs e
    have p := (edge_pos (gap i j x)).mp hx
    have q := (edge_pos (gap i j y)).mp hy
    have a : gap i j (r • x+s • y) = r*gap i j x+s*gap i j y := by
      simp only [gap,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    apply (edge_pos _).mpr
    rw [a]
    have yy := abs_add_le (r*gap i j x) (s*gap i j y)
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs] at yy
    rcases hr.eq_or_lt with z|z
    · linarith [mul_le_mul_of_nonneg_left p.le hr,mul_lt_mul_of_pos_left q
        (by linarith : 0 < s)]
    · linarith [mul_lt_mul_of_pos_left p z,mul_le_mul_of_nonneg_left q.le hs]
  · intro x y;rw [gap_half];exact edge_mid ..

variable [Fintype X]

def gradientWeight (b : Moves X d) (x : X → ℝ) := ∏ i, ∏ j, edge (gap i (b j i) x)

def cost (b : Moves X d) (x y : X → ℝ) :=
  ∑ i, ∑ j, (gap i (b j i) x-gap i (b j i) y)^2

theorem gradientWeight_factor (b : Moves X d) : Factor (gradientWeight b) :=
  Factor.product univ (u:=fun i x => ∏ j, edge (gap i (b j i) x))
    (fun i _ => Factor.product univ (u:=fun j x => edge (gap i (b j i) x))
      (fun j _ => edge_factor i (b j i)))

theorem gradientWeight_pos : 0 < gradientWeight b x ↔ short b x := by
  constructor
  · intro h j i
    apply (edge_pos _).mp
    refine (edge_nn _).lt_of_ne fun e => h.ne' ?_
    exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) e.symm)
  · intro h
    exact prod_pos fun i _ => prod_pos fun j _ => (edge_pos _).mpr (h j i)

theorem gradientWeight_bound (b : Moves X d) (x y : X → ℝ) :
    gradientWeight b x * gradientWeight b y * exp (cost b x y) ≤ gradientWeight b (half x y)^2 := by
  simp only [gradientWeight,cost,exp_sum,← prod_mul_distrib,← prod_pow]
  refine prod_le_prod₀ ?_ ?_
  · intro i _
    exact prod_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (edge_nn _) (edge_nn _)) (exp_pos _).le
  · intro i _
    refine prod_le_prod₀ (fun _ _ => mul_nonneg
      (mul_nonneg (edge_nn _) (edge_nn _)) (exp_pos _).le) ?_
    intro j _
    rw [gap_half];exact edge_est ..

end PureHeat.PL
