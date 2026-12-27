module

public import Heat.ExactResidual
public import Heat.TimeWeight
public import Heat.FullSpace
public import Heat.ClockGauge

/-! Conditioning a genuine autonomous invariant on the finite environment and total. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open PureHeat.Lattice Clock Circuit Classical Charges
variable {d : ℕ} {l : Size d} {T : ℝ} {F : Box l → ℝ}

theorem tick_int (n : ℤ) (x : ℝ) : tickMod (x - -(n:ℝ)*2) = tickMod x := by
  rw [← Int.cast_neg,← zsmul_eq_mul,tick_period.sub_zsmul_eq]

theorem box_project (hd : dimensions d) (ht : 0 < T) (m : Measurable F)
    (p : MemLp F 2 (equilibrium T l)) (h : ∀ t, (F ∘ advance t) =ᵐ[equilibrium T l] F) :
    ∃ G : Env l × ℝ → ℝ, Measurable G ∧
      F =ᵐ[equilibrium T l] (fun y => G (y.1,Circuit.energy y.2)) := by
  have := prob_eq (SitesOf l) (Wire l) ht
  refine total_project Prod.fst hd ht m p ?_
  refine fiber_period ht (fun z : Env l => z.1.2.spacing hd) ?_
  intro n
  have a : ∀ᵐ z ∂Charges.base l, z.1.1 0 ∈ Set.Ioo (0:ℝ) 2 :=
    Measure.quasiMeasurePreserving_fst.ae (PL.root_range l)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,h (-(n:ℝ)*2)] with x i u
  have q : rotate (-(n:ℝ)*2) x.1.1 = x.1.1 := by
    refine Eq.trans ?_ (rotate_start i)
    simp only [rotate,sub_zero,tick_int]
  change F ((rotate (-(n:ℝ)*2) x.1.1,x.1.2),Charges.path 0 (-(n:ℝ)*2) x.1 x.2) = F x at u
  rw [q] at u
  exact u

def clock_mean (G : Env l × ℝ → ℝ) (v : Env l × ℝ) :=
  ∫ t, G (redraw t v.1,v.2) ∂uniformTime

theorem clock_mean_meas {G : Env l × ℝ → ℝ} (p : Measurable G) :
    Measurable (clock_mean G) := by
  have m : Measurable (fun y : ℝ × (Env l × ℝ) => G (redraw y.1 y.2.1,y.2.2)) :=
    p.comp (((redraw_meas l).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  exact (m.stronglyMeasurable.integral_prod_left' (μ:=uniformTime)).measurable

end PureHeat.Ergodic
