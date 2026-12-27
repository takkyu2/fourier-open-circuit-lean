module

public import Heat.BulkProjection
public import Heat.InfiniteRoot
public import Heat.FiniteIntegral
public import Heat.LimitDenominator

/-! In the infinite equilibrium the ordinary invariant sigma-field is static. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open PureHeat.Lattice Clock Circuit Classical
open Charges (uniformTime tickMod Edge)
variable {d : ℕ} {T : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  {F : Y × Bulk.Field d → ℝ}

theorem infinite_integral (hd : dimensions d) (ht : 0 < T) (m : Measurable F)
    (h : ∀ t, (F ∘ Prod.map id (Bulk.act t)) =ᵐ[η.prod (productLaw T (axes d) (Bulk.clockLaw ν))] F) :
    ∃ G : Y × Heights (axes d) → ℝ, Measurable G ∧
      F =ᵐ[η.prod (productLaw T (axes d) (Bulk.clockLaw ν))]
        fun y => G (y.1,Bulk.sweep (y.2.1.1 0) y.2.1) := by
  have := Bulk.bulk_prob ht ν
  let f := Real.arctan ∘ F
  have mf := Real.continuous_arctan.measurable.comp m
  have k (t : ℝ) : (f ∘ Prod.map id (Bulk.act t)) =ᵐ[η.prod
      (productLaw T (axes d) (Bulk.clockLaw ν))] f :=
    (h t).mono fun _ p => congrArg Real.arctan p
  obtain ⟨g,p,u⟩ := bulk_project hd ht mf (arctan_lp m) k
  let P (z : ℝ × (Y × Bulk.Field d)) := g (z.2.1,root z.1 z.2.2.1)
  have mp : Measurable P := p.comp ((measurable_fst.comp measurable_snd).prodMk
    (root_meas.comp (measurable_fst.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
  have b (t : ℝ) : ∀ᵐ x ∂η.prod (productLaw T (axes d) (Bulk.clockLaw ν)),
      P (tickMod (x.2.1.1 0-t),x) = f x := by
    have r := (MeasurePreserving.id η).prod (Bulk.act_mp hd ht ν t)
    filter_upwards [k t,r.quasiMeasurePreserving.ae u] with x a c
    exact c.symm.trans a
  have q : Measurable fun x : Y × Bulk.Field d => x.2.1.1 0 :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_fst.comp measurable_snd))
  refine ⟨Real.tan ∘ meanRoot g,tan_meas.comp (meanRoot_meas p),?_⟩
  filter_upwards [full_turn mf q mp b] with x hx
  simp only [Function.comp_apply,meanRoot,reset_sweep]
  exact (Real.tan_arctan _).symm.trans (congrArg Real.tan hx.symm)

end PureHeat.Ergodic
