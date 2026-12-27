module

public import Heat.BoxProjection
public import Heat.ClockErasure

/-! All measurable first integrals of the finite autonomous flow are static data and the total energy. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open PureHeat.Lattice Clock Circuit Classical Charges
variable {d : ℕ} {l : Size d} {T : ℝ} {F : Box l → ℝ}

theorem tan_meas : Measurable Real.tan := by
  rw [show Real.tan = _ from funext Real.tan_eq_sin_div_cos]
  fun_prop

theorem finite_integral (hd : dimensions d) (ht : 0 < T) (m : Measurable F)
    (h : ∀ t, (F ∘ advance t) =ᵐ[equilibrium T l] F) :
    ∃ G : Env l × ℝ → ℝ, Measurable G ∧ F =ᵐ[equilibrium T l]
      fun x => G (redraw 0 x.1,Circuit.energy x.2) := by
  have := eq_prob ht l
  let f := Real.arctan ∘ F
  have mf := Real.continuous_arctan.measurable.comp m
  have k (t : ℝ) : (f ∘ advance t) =ᵐ[equilibrium T l] f :=
    (h t).mono fun _ p => congrArg Real.arctan p
  obtain ⟨g,p,u⟩ := box_project hd ht mf (arctan_lp m) k
  let P (z : ℝ × Box l) := g (redraw z.1 z.2.1,Circuit.energy z.2.2)
  have mp : Measurable P := p.comp (((redraw_meas l).comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).prodMk (energy_read.comp
      (measurable_snd.comp measurable_snd)))
  have b (t : ℝ) : ∀ᵐ x ∂equilibrium T l, P (tickMod (x.1.1.1 0-t),x) = f x := by
    filter_upwards [k t,(advance_mp hd ht l t).quasiMeasurePreserving.ae u] with x c v
    have e : Circuit.energy (advance t x).2 = Circuit.energy x.2 :=
      conservation (x.1.1.2.spacing hd) 0 t x.2
    rw [e] at v
    exact v.symm.trans c
  have q : Measurable fun x : Box l => x.1.1.1 0 :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_fst.comp measurable_fst))
  refine ⟨Real.tan ∘ clock_mean g,tan_meas.comp (clock_mean_meas p),?_⟩
  filter_upwards [full_turn mf q mp b] with x hx
  have v (r : ℝ) : redraw r (redraw 0 x.1) = redraw r x.1 := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    ext i
    simp only [redraw,reset,PL.move,Pi.add_apply]
    ring
  simp only [Function.comp_apply,clock_mean,v]
  exact (Real.tan_arctan _).symm.trans (congrArg Real.tan hx.symm)

end PureHeat.Ergodic
