module

public import Heat.FieldCurrent
public import Heat.VelocityOrbit

/-! Neither heat nor stretch has a projected component in the full fixed subspace. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

theorem hot_bounded (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (t : ℝ) :
    Bounded T (hot h t) := by
  obtain ⟨_,_,p⟩ := g_bound
  exact Bounded.of_le (Eventually.of_forall (hot_sq hd ht h t))
    (Eventually.of_forall (hot_budget hd ht p h t))

theorem drift_fixed (hd : dimensions d) (ht : 0 < T) (c : SitesOf l → ℝ) (t : ℝ)
    (p : Stable Y) (q : Square T (Y l)) :
    innerV T (Y l) (drift c t) = 0 := by
  obtain ⟨L,u,h⟩ := smoothBound
  unfold innerV drift
  rw [cov_symm,cov_sum_left univ (u:=fun i x => c i * velocity i t x)
    (fun i _ => (vel_sq hd ht u h i t).1.lp.const_mul (c i)) q.lp]
  simp only [cov_mul_left,fun i => speed_fixed hd ht i q p t,mul_zero,sum_const_zero,zero_div]

theorem extension_bounded (hd : dimensions d) (ht : 0 < T)
    {c : Compensation d} (p : FiniteStretch c) (t : ℝ) :
    Bounded T (extension c t) := by
  obtain ⟨B,r⟩ := p
  obtain ⟨L,u,h⟩ := smoothBound
  exact Bounded.of_le (Eventually.of_forall fun l => drift_square hd ht (c l) t)
    (r.mono fun l k => drift_bound hd ht u h (c l) k t)

theorem all_fields (hd : dimensions d) (ht : 0 < T) (p : LocalField T 𝒜 X)
    (k : Fixed T X) (t : ℝ) :
    (∀ h, Invisible T X (hot h t)) ∧
    (∀ c, FiniteStretch c → Invisible T X (extension c t)) := by
  constructor
  · exact fun h => fixed_orthogonal hd ht p k (hot_bounded hd ht h t)
      (fun _ m _ q => hot_zero hd ht h t m q)
  · exact fun c r => fixed_orthogonal hd ht p k (extension_bounded hd ht r t)
      (fun _ m l q => drift_fixed hd ht (c l) t (physical_invariant hd ht m).2 q)

end PureHeat.Charges
