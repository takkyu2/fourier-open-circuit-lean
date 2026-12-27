module

public import Heat.LimitMean

/-! Moving the root height by three volume-preserving shears. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice
variable {X : Type*} {d : ℕ} {b : Moves X d}

@[simp] theorem move_at (i : X) (t : ℝ) (x : X → ℝ) : move i t x i = t := by
  simp [move]

theorem move_undo (i j : X) (x : X → ℝ) (t : ℝ) : move j (x j) (move i t x) = x := by
  ext k
  simp only [move,Pi.add_apply]
  ring

def reanchor (i j : X) : ((X → ℝ) × ℝ) ≃ᵐ ((X → ℝ) × ℝ) where
  toFun z := (move i z.2 z.1,z.1 j)
  invFun z := (move j z.2 z.1,z.1 i)
  left_inv z := Prod.ext (move_undo ..) (move_at ..)
  right_inv z := Prod.ext (move_undo ..) (move_at ..)
  measurable_toFun := by
    change Measurable (fun z : (X → ℝ) × ℝ => (move i z.2 z.1,z.1 j))
    unfold move; fun_prop
  measurable_invFun := by
    change Measurable (fun z : (X → ℝ) × ℝ => (move j z.2 z.1,z.1 i))
    unfold move; fun_prop

variable [Fintype X]

theorem reanchor_mp (i j : X) : MeasurePreserving (reanchor i j) (volume.prod volume) (volume.prod volume) := by
  let A := (volume : Measure (X → ℝ))
  let B := (volume : Measure ℝ)
  have h₁ := (MeasurePreserving.id A).skew_product (μc:=B) (μd:=B)
    (g:=fun x t => t - x i) (by unfold Function.uncurry;fun_prop)
    (ae_of_all _ fun x => (measurePreserving_sub_right B _).map_eq)
  have h₂ := (MeasurePreserving.id B).skew_product (μc:=A) (μd:=A)
    (g:=fun t x => x + fun _ => t) (by unfold Function.uncurry;fun_prop)
    (ae_of_all _ fun x => (measurePreserving_add_right A _).map_eq)
  have h₃ := (MeasurePreserving.id A).skew_product (μc:=B) (μd:=B)
    (g:=fun x t => x j - t) (by unfold Function.uncurry;fun_prop)
    (ae_of_all _ fun x => by
      simp_rw [sub_eq_add_neg]
      exact ((measurePreserving_add_left B (x j)).comp (Measure.measurePreserving_neg B)).map_eq)
  have h := h₃.comp (Measure.measurePreserving_swap.comp
    (h₂.comp (Measure.measurePreserving_swap.comp h₁)))
  apply h.congr (reanchor i j).measurable
  filter_upwards with z
  exact Prod.ext rfl (show z.1 j + (z.2-z.1 i) - (z.2-z.1 i) = z.1 j by ring)

omit [Fintype X] in
theorem gap_move (i j o : X) (t : ℝ) (x : X → ℝ) : gap i j (move o t x) = gap i j x := by
  simp [move,gap]

theorem grad_move (b : Moves X d) (i : X) (t : ℝ) (x : X → ℝ) :
    gradientWeight b (move i t x) = gradientWeight b x := by
  simp only [gradientWeight,gap_move]

theorem reanchor_integral (i j : X) (b : Moves X d) (p q : ℝ → ℝ) (f : (X → ℝ) → ℝ)
    (h : ∀ x t, f (move i t x) = f x) :
    (∫ x, (p (x i) * gradientWeight b x)*f x) * (∫ t, q t) =
      (∫ x, (q (x j) * gradientWeight b x)*f x) * (∫ t, p t) := by
  rw [← integral_prod_mul,← integral_prod_mul,← (reanchor_mp i j).integral_comp']
  refine integral_congr_ae (ae_of_all _ ?_)
  rintro ⟨x,t⟩
  change (p (move i t x i) * gradientWeight b (move i t x))*f (move i t x)*q (x j) = _
  rw [move_at,grad_move,h]
  dsimp
  ring

end PureHeat.PL
