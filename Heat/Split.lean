module

public import Heat.Tilt

/-! Block factorization by a measure preserving replacement, before and after tilting. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w v u f g : Ω → ℝ} {J : Ω × Ω → Ω}

theorem separate (h : MeasurePreserving J (μ.prod μ) μ)
    (hw : Measurable w) (p : ∀ x y, w (J (x,y)) = v x * u y) :
    avg μ w = avg μ v * avg μ u := by
  rw [avg,← expect_push h hw]
  simp only [p]
  exact integral_prod_mul v u

structure Split (μ : Measure Ω) (w v u : Ω → ℝ) (J : Ω × Ω → Ω) : Prop where
  preserve : MeasurePreserving J (μ.prod μ) μ
  all : Weight μ w
  first : Weight μ v
  other : Weight μ u
  factor : ∀ x y, w (J (x,y)) = v x*u y

theorem Split.mean (h : Split μ w v u J) (hf : Measurable f) (p : ∀ x y, f (J (x,y)) = f x) :
    avg (tilt μ w) f = avg (tilt μ v) f := by
  rw [h.all.expect,h.first.expect,separate h.preserve h.all.meas h.factor,
    separate (w:=fun x => w x*f x) (v:=fun x => v x*f x) (u:=u) h.preserve (h.all.meas.mul hf) (by
      intro x y
      rw [h.factor,p]; ring)]
  exact mul_div_mul_right _ _ h.other.mass.ne'

theorem Split.cov (h : Split μ w v u J) (hf : Measurable f) (hg : Measurable g)
    (p : ∀ x y, f (J (x,y)) = f x) (q : ∀ x y, g (J (x,y)) = g y) :
    PureHeat.cov (tilt μ w) f g = avg (tilt μ w) f * avg (tilt μ w) g := by
  change avg (tilt μ w) (fun z => f z*g z) = _
  rw [h.mean hf p,h.all.expect,h.all.expect,h.first.expect,
    separate h.preserve h.all.meas h.factor,
    separate (w:=fun x => w x*(f x*g x)) (v:=fun x => v x*f x) (u:=fun y => u y*g y) h.preserve (h.all.meas.mul (hf.mul hg))
      (by intro x y;rw [h.factor,p,q];ring),
    separate (w:=fun x => w x*g x) (v:=v) (u:=fun y => u y*g y) h.preserve (h.all.meas.mul hg)
      (by intro x y;rw [h.factor,q];ring)]
  have a := h.first.mass
  have b := h.other.mass
  field_simp

end PureHeat.Gibbs
