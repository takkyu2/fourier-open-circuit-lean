module

public import Heat.Source

/-! Thermal mass and heat capacity under the full equilibrium law. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs PureHeat.Lattice Classical
variable {X E : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r z : ℝ} {p q : ℝ → Coeff X}

open Band
variable [Fintype X] {T : ℝ} {i j : Port X} {ν : Measure (Heights b)}

theorem total_heat (hd : dimensions d) (b : Moves X d) (t : ℝ) (z : Sample b) :
    ∑ i, Lattice.energy b i t z = Circuit.energy z.2 := by
  unfold Lattice.energy
  rw [sum_cells]
  exact conservation (z.1.2.spacing hd) ..

theorem heat_avg (hd : dimensions d) (b : Moves X d) (hT : 0 < T) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] (t : ℝ) :
    avg (productLaw T b ν) (fun z => ∑ i, Lattice.energy b i t z) =
      2 * Fintype.card X * T := by
  have := prob_eq X (Links X d) hT
  have : IsProbabilityMeasure (productLaw T b ν) := by unfold productLaw;infer_instance
  rw [avg_sum univ (fun i _ => whole_lp hd b hT ν i t)]
  simp only [whole_avg hd b hT,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem specific_heat (hd : dimensions d) (b : Moves X d) (hT : 0 < T) (ν : Measure (Heights b))
    [IsProbabilityMeasure ν] (t : ℝ) :
    var (productLaw T b ν) (fun z => ∑ i, Lattice.energy b i t z) =
      2 * Fintype.card X * T^2 := by
  have := prob_eq X (Links X d) hT
  unfold var Stats.center
  rw [heat_avg hd b hT,funext (total_heat hd b t)]
  have k : Measurable (fun z : PhaseSpace X d => Circuit.energy z - 2 * Fintype.card X * T) :=
    by unfold Circuit.energy;fun_prop
  exact (ms_push (measurePreserving_snd (μ:=ν)) k).trans (equilibrium_heat _ _ hT)

end PureHeat.Response
