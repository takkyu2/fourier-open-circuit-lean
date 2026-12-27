module

public import Heat.GradientWeight
public import Heat.Fence

/-! Anchored Gibbs densities, thermodynamic normalization and concentration. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real PureHeat.Lattice
variable {X : Type*} {d : ℕ} {i j : X} {b : Moves X d} {x y : X → ℝ} {S : Finset X}

def pin (S : Finset X) (x : X → ℝ) := ∏ i ∈ S, tent 1 (x i)

theorem pin_factor (S : Finset X) : Factor (pin S) :=
  Factor.product _ (u:=fun i x => tent 1 (x i)) (fun i _ => tent_factor zero_le_one i)

theorem pin_pos : 0 < pin S x ↔ ∀ i ∈ S, |x i| < 1 := by
  constructor
  · intro h i hi
    have v : 0 < tent 1 (x i) :=
      (tent_nn _ _).lt_of_ne fun e => h.ne' (prod_eq_zero hi e.symm)
    simpa only [tent_pos,one_mul] using v
  · intro h
    exact prod_pos fun i hi => by simpa only [tent_pos,one_mul] using h i hi

variable [Fintype X]

def anchored (b : Moves X d) (S : Finset X) (x : X → ℝ) := pin S x * gradientWeight b x

theorem anchored_factor (b : Moves X d) (S : Finset X) : Factor (anchored b S) :=
  (pin_factor S).mul (gradientWeight_factor b)

theorem anchored_pos : 0 < anchored b S x ↔ short b x ∧ ∀ i ∈ S, |x i| < 1 := by
  simp only [anchored,mul_pos_iff,not_lt.mpr ((pin_factor S).nn x),
    false_and,or_false,gradientWeight_pos,pin_pos,and_comm]

theorem anchored_law (b : Moves X d) (S : Finset X)
    (h : ∀ i, ∃ v : ℝ, ∀ x, short b x → (∀ j ∈ S, |x j| < 1) → |x i| ≤ v) :
    Law (anchored b S) := by
  choose v p using h
  refine (anchored_factor b S).law
    (HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc (-v) v) isCompact_Icc ?_)
  intro x hx
  have l := anchored_pos.mp (((anchored_factor b S).nn x).lt_of_ne (Ne.symm hx))
  exact ⟨fun i => (abs_le.mp (p i x l.1 l.2)).1,fun i => (abs_le.mp (p i x l.1 l.2)).2⟩

theorem anchored_curvature {F : (X → ℝ) → ℝ} {C : ℝ} (S : Finset X)
    (h : ∀ x y s, s*(F x-F y) ≤ cost b x y + C*s^2) : curvature (anchored b S) F C := by
  intro x y s
  have u := pin_factor S
  have v := gradientWeight_factor b
  calc
    _ ≤ anchored b S x * anchored b S y * exp (cost b x y + C*s^2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h x y s)) (mul_nonneg
        ((anchored_factor b S).nn _) ((anchored_factor b S).nn _))
    _ = (pin S x * pin S y) * (gradientWeight b x * gradientWeight b y * exp (cost b x y))
        * exp (C*s^2) := by rw [anchored,anchored,exp_add];ring
    _ ≤ _ := by
      rw [anchored,mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (u.mid _ _) (gradientWeight_bound ..)
        (mul_nonneg (mul_nonneg (v.nn _) (v.nn _)) (exp_pos _).le) (sq_nonneg _))
        (exp_pos _).le

def regularized (b : Moves X d) (i : X) := anchored b {i}

variable (L : Fin d → ℕ) [∀ j, NeZero (L j)]

theorem regularized_law (i : Torus L) : Law (regularized (periodic L) i) := by
  refine anchored_law _ _ fun j => ?_
  obtain ⟨c,h⟩ := torus_extent L (j-i)
  refine ⟨c+1,fun x hx hj => ?_⟩
  have p := h x hx i
  rw [show i + (j-i) = j by abel] at p
  have y := abs_sub_le (x j) (x i) 0
  simp only [sub_zero] at y
  linarith [hj i (mem_singleton_self _)]

end PureHeat.PL
