module

public import Heat.Profile

/-! The condition on initial temperatures is local on every observation cone. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit Band Gibbs Classical
variable {d : ℕ} {T Q : Temperature d} {P : ℝ → Temperature d} {m U R τ D K ε B : ℝ}
  {l : Size d} {x y : Sites d} {c : SitesOf l → ℝ}

structure LocalMatch (T : Temperature d) (P : ℝ → Temperature d) (m U : ℝ) : Prop where
  bounds : ∀ R, Range (P R) m U
  agree : ∀ R ≥ 1, ∀ x, ‖x‖ ≤ R^2 → P R x = T x

theorem LocalMatch.const (g : Range T m U) : LocalMatch T (fun _ => T) m U :=
  ⟨fun _ => g,fun _ _ _ _ => rfl⟩

theorem reach_small (D τ : ℝ) :
    ∀ᶠ R : ℝ in atTop, reach D τ R + 1 ≤ R^2/2*R := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2*(|D|+3*|τ|+101))] with R h u
  have a : R ≤ R^2 := by nlinarith
  have k := (mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith : 0 ≤ R)).trans
    (mul_le_mul_of_nonneg_left a (abs_nonneg D))
  unfold reach
  linarith [mul_le_mul_of_nonneg_right (le_abs_self τ) (sq_nonneg R),
    mul_le_mul_of_nonneg_right u (sq_nonneg R)]

theorem LocalMatch.window (p : LocalMatch T P m U) (hd : dimensions d) (D τ : ℝ) :
    ∀ᶠ R in atTop, ∀ x : Sites d, Boxed (reach D τ R+1) x → sampled (P R) R x = sampled T R x := by
  filter_upwards [eventually_ge_atTop (1:ℝ),reach_small D τ] with R h r i hi
  apply p.agree R h
  have b (j : Fin d) : ‖position R i j‖ ≤ R^2/2 := by
    change ‖(i j:ℝ)/R‖ ≤ _
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by linarith : 0 < R),div_le_iff₀ (by linarith)]
    exact (hi j).trans r
  apply le_of_sq_le_sq _ (sq_nonneg R)
  rw [EuclideanSpace.norm_sq_eq]
  refine (sum_le_sum (s:=univ) fun j _ => pow_le_pow_left₀ (norm_nonneg _) (b j) 2).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rcases hd with rfl|rfl <;> norm_num <;> nlinarith [sq_nonneg (R^2)]

end PureHeat.Lattice
