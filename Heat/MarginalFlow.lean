module

public import Heat.Autonomous

/-! Local absolute continuity suffices even if the global Gibbs state is singular. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

open Gate
variable {I : Type} [Countable I] {Ω : Type} [MeasurableSpace Ω]

theorem positive_pair (ht : 0 < T) :
    ∀ᵐ x ∂(Gate.law T).prod (Gate.law T), fuel x := by
  have := Gate.prob ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_positive T),
    Measure.quasiMeasurePreserving_snd.ae (ae_positive T),
    Measure.quasiMeasurePreserving_fst.ae (ae_irr (μ:=Gate.law T)),
    Measure.quasiMeasurePreserving_snd.ae (ae_irr (μ:=Gate.law T)),ae_irr_add]
    with q a b c d e
  exact ⟨a,b,c,d,e⟩

theorem marginal_flow (hd : dimensions d) (ht : 0 < T) (b : Moves I d)
    (μ : Measure Ω) (f : Ω → PhaseSpace I d)
    (p : ∀ i j, QuasiMeasurePreserving (fun x => ((f x).1.1 i,(f x).1.2 j))
      μ ((Gate.law T).prod (Gate.law T)))
    (a : ∀ e, QuasiMeasurePreserving (fun x => (f x).2.1 e) μ coin)
    (c : ∀ e, QuasiMeasurePreserving (fun x => (f x).2.2 e) μ coin) :
    ∀ᵐ x ∂μ, safe (f x) ∧ ∀ h, short b h → Complete b h (f x) := by
  have z : ∀ᵐ x ∂μ, safe (f x) :=
    (ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => (p i j).ae (positive_pair ht))).and
      ((ae_all_iff.mpr fun e => (a e).ae ae_seed).and
        (ae_all_iff.mpr fun e => (c e).ae ae_seed))
  exact z.mono fun _ u => ⟨u,fun _ k => complete hd k u⟩

end PureHeat.Charges
