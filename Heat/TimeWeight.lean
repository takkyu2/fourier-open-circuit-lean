module

public import Heat.ClockPair

/-! Projecting arbitrary bounded weights to their dependence on relative coordinates and marks. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {v w : Letter} {f g : ℝ → ℝ}

def timeWeight (R : Weights d) : Weights d :=
  fun l i z => ∫ t, R l i (redraw t z) ∂uniformTime

theorem redraw_meas (l : Size d) : Measurable (Function.uncurry (redraw (l:=l))) :=
  (reset_meas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
    (measurable_snd.comp measurable_snd)

theorem redraw_rotate (t u : ℝ) (z : Env l) : redraw t (rename u z) = redraw t z := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  ext i
  simp only [redraw,rename,rotate,reset,PL.move,Pi.add_apply]
  ring

theorem Minor.timeWeight (m : Minor M R) : Minor M (Charges.timeWeight R) := by
  refine ⟨m.nn,fun l i => (((m.meas l i).comp (redraw_meas l)).stronglyMeasurable.integral_prod_left'
    (μ:=uniformTime)).measurable,?_⟩
  intro l i z
  rw [Charges.timeWeight,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (m.size l i (redraw t z)))).trans ?_
  simp

theorem cycle_simple (m : Minor M R) (a : Idx d) (f : ℝ → ℝ) (hf : Measurable f) :
    period (simple R a f) = simple (timeWeight R) a f := by
  funext l x
  have p : Measurable (simple R a f l) :=
    Finset.measurable_fun_sum _ fun i _ => ((m.meas l i).comp measurable_fst).mul
      (hf.comp ((value_meas _).comp measurable_snd))
  have b (i) : Integrable (fun t => R l i (redraw t x.1)) uniformTime := by
    refine Integrable.of_bound (((m.meas l i).comp (redraw_meas l)).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable M ?_
    exact ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (m.size l i (redraw t x.1))
  rw [period,reset_average p x]
  simp only [simple,timeWeight]
  erw [integral_finsetSum univ (fun i _ => (b i).mul_const (f (value (loc a l i) x.2)))]
  simp only [integral_mul_const]

theorem Invariant.time_weight (h : Invariant T X) (m : Minor M R) (g : Centered T v)
    (a : Idx d) : Same T X (Charges.simple R a v.eval)
      (Charges.simple (timeWeight R) a v.eval) := by
  rw [← cycle_simple m a _ v.cont.measurable]
  exact (h.period ((g.zeroMean h.temp).bounded h.temp m a)
    (fun s => h.rephase m g a (-s))).symm

end PureHeat.Charges
