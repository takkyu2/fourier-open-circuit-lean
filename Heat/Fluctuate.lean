module

public import Heat.PerVolume
public import Heat.Variance

/-! Center an arbitrary square-integrable local reading at fixed environmental data. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {X Y : Box l → ℝ} {F G : Reading J → ℝ}

def fluctAt (T : ℝ) (X : Box l → ℝ) (z : Box l) := X z - ∫ x, X (z.1,x) ∂law T l

theorem Square.fluctuation (ht : 0 < T) (p : Square T X) : Square T (fluctAt T X) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  let u (z : Env l) := ∫ x, X (z,x) ∂law T l
  have k : Integrable (fun z => ∫ x, X (z,x)^2 ∂law T l) (base l) :=
    (show Integrable (fun x => X x^2) ((base l).prod (law T l)) from
      p.lp.integrable_sq).integral_prod_left
  have m : Measurable u :=
    (p.meas.stronglyMeasurable.integral_prod_right' (ν:=law T l)).measurable
  have w : MemLp u 2 (base l) := by
    apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    apply k.mono' (m.pow_const 2).aestronglyMeasurable
    filter_upwards [square_fiber ht p] with z b
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h := cov_sq b (memLp_const (1:ℝ))
    simpa only [cov,ms,mul_one,one_pow,integral_const,probReal_univ,one_smul] using h
  exact p.minus ⟨m.comp measurable_fst,w.comp_measurePreserving measurePreserving_fst⟩

theorem fluct_mean (ht : 0 < T) (p : Square T X) :
    ∀ᵐ z ∂base l, (∫ x, fluctAt T X (z,x) ∂law T l) = 0 := by
  have := prob_eq (SitesOf l) (Wire l) ht
  filter_upwards [square_fiber ht p] with z b
  exact centered_avg b

end PureHeat.Charges
