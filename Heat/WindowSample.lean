module

public import Heat.Senses
public import Heat.SamplingGrid

/-! A fixed set of random coordinates for all periodic observation windows. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open PureHeat.PL
open PureHeat.Spatial (Place dial mark dial_mp index index_inj backLink back_inj
  restrictGas stream_inj)
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {a : Lift l} {r : ℝ} {F G : Reading J → ℝ}

abbrev Paint (d : ℕ) := Sites d → Mark d
abbrev GasArray (d : ℕ) := PhaseSpace (Sites d) d
abbrev Auxiliary (d : ℕ) := ℝ × Paint d × GasArray d

def inks (d : ℕ) : Measure (Paint d) :=
  Measure.infinitePi (fun _ : Sites d => stream (Fin (2*d+1)))

def colors (T : ℝ) (d : ℕ) : Measure (Auxiliary d) :=
  uniformTime.prod ((inks d).prod (eqLaw (Sites d) (Edge d) T))

instance (d : ℕ) : IsProbabilityMeasure (inks d) := by unfold inks; infer_instance

theorem colors_prob (ht : 0 < T) (d : ℕ) : IsProbabilityMeasure (colors T d) := by
  have := prob_eq (Sites d) (Edge d) ht
  unfold colors
  infer_instance

def sampleView (J : Finset (Sites d)) (x : Sites d → ℝ) (z : Auxiliary d) : Reading J
  | .inl _ => fenced (tickMod z.1/2)
  | .inr (.inl (v,j)) => fenced (gap v.1 (axes d j v.1) x)
  | .inr (.inr (.inl (v,j))) => fenced (z.2.1 v.1 j)
  | .inr (.inr (.inr (.inl a))) => fenced (Real.exp (-value a.1 z.2.2))
  | .inr (.inr (.inr (.inr b))) => fenced (seed b.1.1 b.1.2 z.2.2)

theorem sampleView_meas (J : Finset (Sites d)) : Measurable (Function.uncurry (sampleView J)) := by
  apply Measurable.of_eval
  rintro (_ | (⟨v,j⟩ | (⟨v,j⟩ | (a | b))))
  · simp only [Function.uncurry,sampleView]; fun_prop
  · simp only [Function.uncurry,sampleView,gap]; fun_prop
  · simp only [Function.uncurry,sampleView]; fun_prop
  · simp only [Function.uncurry,sampleView]
    exact fenced_meas.comp (Real.measurable_exp.comp
      ((value_meas _).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).neg)
  · simp only [Function.uncurry,sampleView]; fun_prop

end PureHeat.Charges
