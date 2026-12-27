module

public import Heat.TermValues

/-! After a phase average a label-free product is a bounded local gradient. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {D H : Panel d} {P Q : Finset (Idx d)} {U : Finset (Tape d)}
  {a c : Idx d} {R S : Weights d} {φ : Alphabet d} {b : Bool} {e : Wire l}

namespace Term

theorem ambient_bounded (p : Term d) : Minor 1 p.ambient := by
  obtain ⟨_,m,_⟩ := local_minor p.grad
  refine ⟨zero_le_one,fun l i => ?_,fun l i z => prod_small (p.clock.bd _) (p.small _)⟩
  have h : Measurable (fun z : Env l => z.1.1 i) :=
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_fst)
  exact (p.clock.meas.comp (mod_meas.comp h)).mul (m.meas l i)

theorem env_bounded (p : Term d) (J : Finset (Sites d)) : Minor 1 (p.env J) := by
  refine ⟨zero_le_one,fun l i => (p.ambient_bounded.meas l i).mul
    (Finset.measurable_fun_prod _ fun v _ => (p.label v).meas.comp
      ((measurable_pi_apply _).comp measurable_snd)),?_⟩
  intro l i z
  apply prod_small (p.ambient_bounded.size _ _ _)
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact prod_small ((p.label a).bd _) ih

theorem average_ambient (p : Term d) :
    timeWeight p.ambient = rooted (gradScale (∫ t, p.clock.ev t ∂uniformTime) p.grad) := by
  funext l i z
  simp only [timeWeight,ambient,redraw,reset,rooted,PL.LocalGradient.factor,PL.relative_move,
    gradScale,integral_mul_const]
  congr 1
  have g := expect_push (tick_mp (z.1.1 0 - z.1.1 i)) p.clock.meas
  simp only [PL.move,Pi.add_apply]
  convert g using 1
  congr 1
  ext t
  congr 2
  ring

end Term

end PureHeat.Charges
