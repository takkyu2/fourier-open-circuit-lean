module

public import Heat.InfiniteIntegral

/-! Two-sided characterizations of the ordinary invariant sigma-fields. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open PureHeat.Lattice Clock Circuit Classical
open Charges (uniformTime tickMod Edge)
variable {d : ℕ} {T : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  {F : Y × Bulk.Field d → ℝ}

theorem recenter (a : Heights (axes d)) (t : ℝ) :
    Bulk.sweep ((Bulk.sweep t a).1 0) (Bulk.sweep t a) = Bulk.sweep (a.1 0) a := by
  apply Subtype.ext
  ext i
  obtain ⟨n,u⟩ := Bulk.sweep_height a t
  rw [center_height,center_height,u,u]
  ring

theorem infinite_iff (hd : dimensions d) (ht : 0 < T) (m : Measurable F) :
    (∀ t, (F ∘ Prod.map id (Bulk.act t)) =ᵐ[η.prod (productLaw T (axes d) (Bulk.clockLaw ν))] F) ↔
      ∃ G : Y × Heights (axes d) → ℝ, Measurable G ∧
        F =ᵐ[η.prod (productLaw T (axes d) (Bulk.clockLaw ν))]
          fun y => G (y.1,Bulk.sweep (y.2.1.1 0) y.2.1) := by
  refine ⟨infinite_integral hd ht m,?_⟩
  rintro ⟨g,_,p⟩ t
  have := Bulk.bulk_prob ht ν
  have r := (MeasurePreserving.id η).prod (Bulk.act_mp hd ht ν t)
  filter_upwards [p,r.quasiMeasurePreserving.ae p] with x a b
  exact b.trans ((congrArg (fun y => g (x.1,y)) (recenter x.2.1 t)).trans a.symm)

open Charges

theorem finite_iff {l : Size d} {f : Box l → ℝ} (hd : dimensions d) (ht : 0 < T)
    (m : Measurable f) :
    (∀ t, (f ∘ advance t) =ᵐ[equilibrium T l] f) ↔
      ∃ G : Env l × ℝ → ℝ, Measurable G ∧ f =ᵐ[equilibrium T l]
        fun x => G (redraw 0 x.1,Circuit.energy x.2) := by
  refine ⟨finite_integral hd ht m,?_⟩
  rintro ⟨g,_,p⟩ t
  filter_upwards [p,(advance_mp hd ht l t).quasiMeasurePreserving.ae p] with x a b
  have k : Circuit.energy (advance t x).2 = Circuit.energy x.2 :=
    conservation (x.1.1.2.spacing hd) 0 t x.2
  exact b.trans ((congrArg g (Prod.ext (redraw_rotate 0 t x.1) k)).trans a.symm)

end PureHeat.Ergodic
