module

public import Heat.Darboux

/-! Product densities on a finite coordinate field. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


variable {I J A B : Type} [Fintype I] [Fintype J]
  [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
  {f : ℝ → ENNReal}

def productWeight (f : ℝ → ENNReal) (x : I → ℝ) := ∏ i, f (x i)

theorem meas_prod (h : Measurable f) : Measurable (productWeight (I:=I) f) :=
  Finset.measurable_fun_prod _ fun i _ => h.comp (measurable_pi_apply i)

theorem density_map {F : A → B} (p : MeasurePreserving F μ ν) {w : B → ENNReal}
    (h : Measurable w) (g : A → ENNReal) (q : ∀ x, w (F x) = g x) :
    MeasurePreserving F (μ.withDensity g) (ν.withDensity w) := by
  refine ⟨p.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply p.measurable hs,withDensity_apply _ (p.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator hs,← p.lintegral_comp (h.indicator hs),
    ← lintegral_indicator (p.measurable hs)]
  exact lintegral_congr fun x => by by_cases h : F x ∈ s <;> simp [h,q]

variable [SigmaFinite (volume.withDensity f)]

theorem density_fin (h : Measurable f) (n : ℕ) :
    Measure.pi (fun _ : Fin n => volume.withDensity f) =
      volume.withDensity (productWeight (I:=Fin n) f) := by
  induction n with
  | zero =>
    have w : productWeight (I:=Fin 0) f = 1 := by ext; simp [productWeight]
    rw [w,withDensity_one,volume_pi]
    exact Measure.pi_eq (fun s _ => by simp [Measure.pi_pi])
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    apply E.map_measurableEquiv_injective
    have v : MeasurePreserving E volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove _ _
    have g := density_map v (w:=fun p => f p.1 * productWeight f p.2)
      ((h.comp measurable_fst).mul ((meas_prod h).comp measurable_snd))
      (productWeight f) (fun x => by
        change f (x 0) * (∏ j, f (x (Fin.succAbove 0 j))) = ∏ j, f (x j)
        rw [Fin.succAbove_zero,Fin.prod_univ_succ (fun j => f (x j))])
    rw [g.map_eq,← prod_withDensity h (meas_prod h),← ih]
    exact (measurePreserving_piFinSuccAbove (fun _ => volume.withDensity f) _).map_eq


theorem density_pi (h : Measurable f) (I : Type) [Fintype I] :
    Measure.pi (fun _ : I => volume.withDensity f) =
      volume.withDensity (productWeight (I:=I) f) := by
  let e := Fintype.equivFin I
  let E := (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card I) => ℝ) e)
  apply E.map_measurableEquiv_injective
  have v : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ _
  have g := density_map v (meas_prod h) (productWeight f) (fun x => by
    symm
    refine Fintype.prod_equiv e _ _ ?_
    intro i
    exact congrArg f (Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e x i).symm)
  rw [g.map_eq,← density_fin h]
  exact (measurePreserving_piCongrLeft (fun _ => volume.withDensity f) e).map_eq

end PureHeat.Mechanics
