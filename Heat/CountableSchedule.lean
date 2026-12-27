module

public import Heat.CountableUpdate

/-! The section at fixed times is jointly measurable in all countably many angles and gas coordinates. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Wiring
variable {Ω X E : Type*} [MeasurableSpace Ω] [Countable E] {A : Ω → E → ℝ}
  {w : Wiring X E} {Z : Ω → Config X E}

theorem tick_meas (hA : ∀ e, Measurable fun z => A z e) (hs : ∀ z, Spaced w (A z))
    (hZ : Measurable Z) (t : ℝ) {u : ℝ} (hu : u ≤ step)
    {F : Gate.State → Gate.State} (hF : Measurable F) :
    Measurable fun z => w.update (hit (A z) t u) F (Z z) := by
  have k := Env.hit_meas hA t u
  have p (e : E) : Measurable fun z => F (w.get (Z z) e) :=
    hF.comp ((w.measurable_get e).comp hZ)
  unfold Wiring.update
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_)
  · exact write_meas k (fun z => ((hs z).matching t hu).1)
      (Measurable.of_eval fun e => (p e).fst.fst) hZ.fst.fst
  · exact write_meas k (fun z => ((hs z).matching t hu).2)
      (Measurable.of_eval fun e => (p e).fst.snd) hZ.fst.snd
  · exact Measurable.of_eval fun e => Measurable.ite (k e) (p e).snd.fst
      ((measurable_pi_apply e).comp hZ.snd.fst)
  · exact Measurable.of_eval fun e => Measurable.ite (k e) (p e).snd.snd
      ((measurable_pi_apply e).comp hZ.snd.snd)

theorem section_meas (hA : ∀ e, Measurable fun z => A z e) (hs : ∀ z, Spaced w (A z))
    (t u : ℝ) (hZ : Measurable Z) : Measurable fun z => sectionAt w (A z) t u (Z z) := by
  refine Clock.generate (fun u => ∀ (t : ℝ) (Z : Ω → Config X E), Measurable Z →
    Measurable (fun z => sectionAt w (A z) t u (Z z))) ?_ ?_ ?_ u t Z hZ
  · intro v hv t Z hZ
    simp only [sectionAt,fun z => (hs z).small hv,next]
    exact tick_meas hA hs hZ _ hv.2 Gate.measurable_scatter
  · intro t Z hZ
    simp only [sectionAt,fun z => (hs z).minus ⟨step_pos.le,le_rfl⟩,prev]
    exact tick_meas hA hs hZ _ le_rfl Gate.equiv.measurable_invFun
  · intro u v p q t Z hZ
    simp only [fun z => (hs z).sections t u v]
    exact q _ _ (p _ _ hZ)

end PureHeat.Bulk
