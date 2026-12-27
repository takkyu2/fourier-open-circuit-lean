module

public import Heat.Copied
public import Heat.Overhead

/-! Finite probes, exact naturality and deterministic oscillation estimates. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice Classical
variable {d : ℕ} {X Y : Type} {b c : Moves X d} {q : Moves Y d} {F : Fin d → Finset X}

def lengthOne [Fintype X] (b : Moves X d) (x y : X → ℝ) :=
  ∑ i, ∑ j, |gap i (b j i) x-gap i (b j i) y|

/-- Test families used in the proof. The bounds are on sums of oscillations,
with no hypothesis about thermodynamic limits. -/
structure Probe (d : ℕ) where
  read : {X : Type} → Moves X d → X → (X → ℝ) → ℝ
  cont : ∀ {X : Type} (b : Moves X d) (i : X), Continuous (read b i)
  bound : ℝ
  pos : 0 ≤ bound
  small : ∀ {X : Type} (b : Moves X d) i x, |read b i x| ≤ bound
  covariant : ∀ {X Y : Type} {b : Moves X d} {q : Moves Y d} (p : X → Y),
    (∀ j i, p (b j i) = q j (p i)) →
    ∀ i y, read b i (y ∘ p) = read q (p i) y
  variation : ∀ {X : Type} [Fintype X] (b : Moves X d) x y,
    ∑ i, |read b i x-read b i y| ≤ bound*lengthOne b x y
  defect : ∀ {X : Type} [Fintype X] {b c : Moves X d} {F : Fin d → Finset X},
    Rewire b c F → ∀ x, ∑ i, |read b i x-read c i x| ≤ bound*count F

namespace Probe

variable (f : Probe d) [Fintype X]

def total (b : Moves X d) (x : X → ℝ) := ∑ i, f.read b i x

theorem continuous_total (b : Moves X d) : Continuous (f.total b) :=
  continuous_finsetSum _ fun i _ => f.cont b i

theorem wire_gap (h : Rewire b c F) (x : X → ℝ) :
    |f.total b x-f.total c x| ≤ f.bound*count F := by
  rw [total,total,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (f.defect h x)

def price (f : Probe d) := (d:ℝ)*f.bound^2

theorem total_cost (b : Moves X d) (x y : X → ℝ) (s : ℝ) :
    s*(f.total b x-f.total b y) ≤ cost b x y + Fintype.card X * f.price * s^2 := by
  have p : |f.total b x-f.total b y| ≤ f.bound * lengthOne b x y := by
    rw [total,total,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (f.variation b x y)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left p (abs_nonneg s)).trans ?_
  have h (a : ℝ) :
      |s| * (f.bound*|a|) ≤ a^2+f.bound^2*s^2 := by
    have t := sq_nonneg (|a| - f.bound * |s|)
    rw [sub_sq,sq_abs,mul_pow,sq_abs] at t
    nlinarith [sq_nonneg (f.bound*s)]
  have e : Fintype.card X * f.price * s^2 =
      ∑ _ : X, ∑ _ : Fin d, f.bound^2*s^2 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,price];ring
  rw [e]
  simp only [lengthOne,mul_sum,cost,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

end Probe

end PureHeat.PL
