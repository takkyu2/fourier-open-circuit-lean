module

public import Heat.HeatStatic

/-! Orthogonality extends by the volume-normalized Cauchy–Schwarz inequality. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

theorem fixed_orthogonal (hd : dimensions d) (ht : 0 < T) (p : LocalField T 𝒜 X)
    (f : Fixed T X) (g : Bounded T Y)
    (k : ∀ Z ∈ physicalSpan T 𝒜, ∀ l, Square T (Z l) → innerV T (Z l) (Y l) = 0) :
    Invisible T X Y := by
  have q := (closure_fixed hd ht (p.bounded hd ht) (p.dense hd ht)).mp f
  obtain ⟨D,u,h⟩ := g.bound
  apply Metric.tendsto_nhds.mpr
  intro ε a
  obtain ⟨Z,m,w⟩ := q (ε^2/(2*D)) (by positivity)
  filter_upwards [p.1,g.sq,(physical_invariant hd ht m).1.square,h,w] with l r t s c b
  have e := (innerV_dist r s t).trans (mul_le_mul b c (sqV_pos _ _) (by positivity))
  rw [k Z m l s,sub_zero,div_mul_eq_mul_div] at e
  rw [Real.dist_eq,sub_zero]
  apply lt_of_pow_lt_pow_left₀ 2 a.le
  rw [sq_abs]
  exact e.trans_lt ((div_lt_iff₀ (by positivity : 0 < 2*D)).mpr
    (by nlinarith [mul_pos (sq_pos_of_pos a) u]))

end PureHeat.Charges
