module

public import Heat.PeriodAverage

/-! Conditional averaging of the clock acts contractively on square-integrable fluctuations. -/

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

theorem Square.period_bound (a : Square T F) (ht : 0 < T) :
    Square T (projectClock F) ∧ sqV T (projectClock F) ≤ sqV T F := by
  have := eq_prob ht l
  let g : ℝ × Box l → ℝ := F ∘ Function.uncurry repaint
  have m : Measurable g := a.meas.comp (repaint_meas l)
  have u : MemLp g 2 (uniformTime.prod (equilibrium T l)) :=
    a.lp.comp_measurePreserving (repaint_joint ht l)
  have k := u.integrable_sq.integral_prod_right
  have b : ∀ᵐ x ∂equilibrium T l, projectClock F x ^ 2 ≤ ∫ t, g (t,x)^2 ∂uniformTime := by
    filter_upwards [u.integrable_sq.prod_left_ae] with x hx
    have c : MemLp (fun t => g (t,x)) 2 uniformTime :=
      (memLp_two_iff_integrable_sq (m.comp (measurable_id.prodMk
        measurable_const)).aestronglyMeasurable).mpr hx
    have v := cov_sq c (memLp_const (1:ℝ))
    change (∫ t, g (t,x) ∂uniformTime)^2 ≤ _
    simpa only [cov,mul_one,ms,one_pow,integral_const,probReal_univ,one_smul] using v
  have j := (avg_meas a.meas).pow_const 2
  have i : Integrable (fun x => projectClock F x^2) (equilibrium T l) := by
    refine k.mono' j.aestronglyMeasurable ?_
    exact b.mono fun _ h => by rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨⟨avg_meas a.meas,
    (memLp_two_iff_integrable_sq (avg_meas a.meas).aestronglyMeasurable).mpr i⟩,?_⟩
  apply div_le_div_of_nonneg_right _ (vol_pos l).le
  refine (integral_mono_ae i k b).trans_eq ?_
  exact (integral_prod_symm _ u.integrable_sq).symm.trans
    (ms_push (repaint_joint ht l) a.meas)

theorem Bounded.period (p : Bounded T Y) (ht : 0 < T) :
    Bounded T (Charges.period Y) := by
  obtain ⟨C,a,b⟩ := p.bound
  exact ⟨p.sq.mono fun _ u => (u.period_bound ht).1,C,a,
    (p.sq.and b).mono fun _ w => (w.1.period_bound ht).2.trans w.2⟩

end PureHeat.Charges
