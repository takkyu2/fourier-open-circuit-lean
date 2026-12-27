module

public import Heat.Rates

/-! Derivatives from continuous rates on the positive half-line. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

/-- A difference quotient supplied by a conservation identity. Only continuity of
its right hand side is needed, without a moment assumption on the weight. -/
theorem zero_slope {s : ℝ} {f g k : ℝ → ℝ}
    (a : HasDerivAt f 0 s) (b : Tendsto k (𝓝 s) (𝓝 0))
    (v : ∀ᶠ t in 𝓝 s, g t - f t = (t-s)*k t) : HasDerivAt g 0 s := by
  have p : HasDerivAt (fun t => (t-s)*k t) 0 s := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t => s+t) (𝓝[≠] (0:ℝ)) (𝓝 s) := by
      have u : Tendsto (fun t : ℝ => s+t) (𝓝 0) (𝓝 (s+0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at u
      exact u.mono_left nhdsWithin_le_nhds
    refine (b.comp h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : t ≠ 0 := ht
    simp [smul_eq_mul,ne]
  have q := a.add p
  rw [zero_add] at q
  exact q.congr_of_eventuallyEq (v.mono fun t e => by dsimp;linarith)

theorem zero_constant {f : ℝ → ℝ}
    (a : ∀ s : ℝ, 0 < s → HasDerivAt f 0 s)
    (b : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)) (s : ℝ) (h : 0 < s) : f s = 0 := by
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), f s = f t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
      (fun u hu => (a _ hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (a _ hu).deriv) h ht
  exact tendsto_nhds_unique ((tendsto_const_nhds (x:=f s)).congr' e) b

end PureHeat.Ergodic
