module

public import Heat.RimCount

/-! The total boundary cost per site vanishes in the rectangular filter. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real PureHeat.Lattice
variable {d : ℕ}

theorem directions (j : Fin d) : Tendsto (fun l : Size d => (l.L j : ℝ)) (volumes d) atTop :=
  tendsto_comap.mono_left (iInf_le _ j)

theorem overhead_zero (d : ℕ) : Tendsto (@overhead d) (volumes d) (𝓝 0) := by
  have v (j : Fin d) : Tendsto (fun l : Size d => 5000*(1+(l.L j:ℝ))) (volumes d) atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_const_nhds.add_atTop (directions j))
  have k (j : Fin d) :
      Tendsto (fun l : Size d => 2*logCost (l.L j)/(l.L j:ℝ)) (volumes d) (𝓝 0) := by
    have r := ((tendsto_pow_log_div_mul_add_atTop (1/5000) (-1) 1 (by norm_num)).comp
      (v j)).const_mul 2
    have e (x : ℝ) : 1/5000*(5000*(1+x)) + -1 = x := by ring
    simp only [Function.comp_def,e,pow_one,← mul_div_assoc,mul_zero] at r
    simpa only [logCost,add_comm (1:ℝ)] using r
  unfold overhead
  simpa using tendsto_finsetSum univ (fun j _ => k j)

theorem boundary_zero (d : ℕ) : Tendsto (@boundary d) (volumes d) (𝓝 0) := by
  have k (j : Fin d) : Tendsto (fun l : Size d => 2/(l.L j:ℝ)) (volumes d) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (directions j)
  unfold boundary
  simpa using tendsto_finsetSum univ (fun j _ => k j)

end PureHeat.PL
