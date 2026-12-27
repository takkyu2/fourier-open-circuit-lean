module

public import Heat.BoxProjection
public import Heat.JointPaths

/-! The ordinary infinite-volume invariant, before removing the root angle. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open PureHeat.Lattice Clock Circuit Classical
open Charges (uniformTime tickMod Edge)
variable {d : ℕ} {T : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsProbabilityMeasure η]
  {F : Y × Bulk.Field d → ℝ}

/-- Independent static marks may be carried along with the infinite field. -/
theorem bulk_project (hd : dimensions d) (ht : 0 < T) (m : Measurable F)
    (p : MemLp F 2 (η.prod (productLaw T (axes d) (Bulk.clockLaw ν))))
    (h : ∀ t, (F ∘ Prod.map id (Bulk.act t)) =ᵐ[η.prod (productLaw T (axes d) (Bulk.clockLaw ν))] F) :
    ∃ G : Y × Heights (axes d) → ℝ, Measurable G ∧
      F =ᵐ[η.prod (productLaw T (axes d) (Bulk.clockLaw ν))] fun y => G (y.1,y.2.1) := by
  have := prob_eq (Sites d) (Edge d) ht
  have u := measurePreserving_prodAssoc η (Bulk.clockLaw ν) (eqLaw (Sites d) (Edge d) T)
  have k : ∀ᵐ z ∂η.prod (Bulk.clockLaw ν), Fixed (wiring (axes d)) (phase d z.2.1) 0 T
      (fun x => F (z.1,z.2,x)) := by
    refine fiber_period (F:=F ∘ MeasurableEquiv.prodAssoc) ht
      (fun z : Y × Heights (axes d) => z.2.2.spacing hd) ?_
    intro n
    have a : ∀ᵐ z ∂η.prod (Bulk.clockLaw ν), z.2.1 0 ∈ Set.Ioo (0:ℝ) 2 :=
      Measure.quasiMeasurePreserving_snd.ae (Bulk.ae_clock ν)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
      u.quasiMeasurePreserving.ae (h (-(n:ℝ)*2))] with x i b
    have q : Bulk.sweep (-(n:ℝ)*2) x.1.2 = x.1.2 := by
      refine Eq.trans ?_ (Bulk.sweep_start i)
      simp only [Bulk.sweep,sub_zero,tick_int]
    change F (x.1.1,Bulk.sweep (-(n:ℝ)*2) x.1.2,
      mesh (axes d) x.1.2.1 0 (-(n:ℝ)*2) x.2) = _ at b
    rw [q] at b
    exact b
  obtain ⟨g,v,j⟩ := static_project Prod.snd hd ht (m.comp u.measurable)
    (p.comp_measurePreserving u) k
  exact ⟨g,v,(u.symm MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae j⟩

end PureHeat.Ergodic
