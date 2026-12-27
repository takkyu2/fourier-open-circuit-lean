module

public import Heat.Displaced

/-! Displacement is equidistributed and tends to the initial condition. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Wiring Clock Classical Charges Circuit Product
variable {X E : Type} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {t u T : ℝ}

variable [Countable X] [Countable E] {F : Config X E → ℝ}

omit [Countable X] [Countable E] in
theorem aligned_limit {Y : ℕ → Config X E}
    (k : ∀ n, Aligned (fun _ => (1/2)^n) x (Y n)) :
    Tendsto Y atTop (𝓝 x) := by
  refine Tendsto.prodMk_nhds (mx:=fun n => (Y n).1)
    (my:=fun n => (Y n).2) ?_ (Tendsto.prodMk_nhds
      (mx:=fun n => (Y n).2.1) (my:=fun n => (Y n).2.2) ?_ ?_)
  · exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => (k n).p.symm)
  · exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => (k n).fresh.symm)
  · rw [tendsto_pi_nhds]
    intro e
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1:ℝ)/2 < 1))
      (fun _ => dist_nonneg) (fun n => by rw [dist_comm,Real.dist_eq];exact (k n).gap e)

theorem disp_mp (hs : Spaced w a) (ht : 0 < T) (b : Bool) (t : ℝ) (n : ℕ) :
    MeasurePreserving (displaced w a b t n)
      ((eqLaw X E T).prod (stream E)) (eqLaw X E T) := by
  have := prob_eq X E ht
  exact (hs.mp ht _ _).comp ((fill_mp ht b).comp
    ((hs.mp ht t _).prod (MeasurePreserving.id (stream E))))

theorem disp_limit (hs : Spaced w a) (ht : 0 < T) (b : Bool) (t : ℝ) :
    ∀ᵐ z ∂(eqLaw X E T).prod (stream E),
      Tendsto (fun n => displaced w a b t n z) atTop (𝓝 z.1) := by
  have := prob_eq X E ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_safe (fun _ => ht)),
    Measure.quasiMeasurePreserving_snd.ae ae_ready] with ⟨x,q⟩ i j
  cases b
  · have c : Continuous (turn (X:=X) (E:=E)) := by unfold turn;fun_prop
    exact (c.tendsto (turn x)).comp (aligned_limit fun n => near hs false t n i j)
  · exact aligned_limit fun n => near hs true t n i j

end PureHeat.Ergodic
