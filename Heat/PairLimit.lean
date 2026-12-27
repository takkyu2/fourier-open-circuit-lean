module

public import Heat.PairWeight

/-! For an invariant field, the weighted pairing recovers the zero-lag pairing at any fixed positive width. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Process
variable {d : ℕ} {l : Size d} {s t T B C L : ℝ}
  {J : ℝ → Family d} {X Y : Family d}

theorem Current.pair_limit (p : Current T J) (hd : dimensions d) (ht : 0 < T)
    (q : Bounded T X) (h : Fixed T X) (hs : 0 < s) :
    Tendsto (fun l => s * lap s (pairing T X J l) - pairing T X J l 0) (volumes d) (𝓝 0) := by
  have : (volumes d).IsCountablyGenerated := by unfold volumes;infer_instance
  let D (l : Size d) (t : ℝ) := pairing T X J l t - pairing T X J l 0
  have k (t : ℝ) : Tendsto (fun l => D l t) (volumes d) (𝓝 0) := by
    unfold D pairing
    rw [p.at_zero t]
    exact h.stationary hd ht q.sq p.bound t
  obtain ⟨A,_,r⟩ := q.bound
  obtain ⟨U,_,w⟩ := p.bound.bound
  have e : Tendsto (fun l => lap s (D l)) (volumes d) (𝓝 0) := by
    have z : lap s (fun _ => 0) = 0 := by simp [lap]
    rw [← z]
    refine tendsto_integral_filter_of_dominated_convergence (fun t => damp s t * (2*(A+U)))
      ?_ ?_ ((damp_int hs).mul_const _) (ae_of_all _ fun t => tendsto_const_nhds.mul (k t))
    · filter_upwards [q.sq] with l a
      have g := p.pair_meas ht a
      unfold D damp
      fun_prop
    filter_upwards [q.sq,r,w] with l a b c
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (damp_pos _ _)]
    apply mul_le_mul_of_nonneg_left _ (damp_pos _ _).le
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (p.pair_bound hd ht a b c t) (p.pair_bound hd ht a b c 0))
  have a := e.const_mul s
  rw [mul_zero] at a
  apply a.congr'
  filter_upwards [q.sq,r,w] with l u b c
  have g := regular_bounded hs (p.pair_meas ht u) (p.pair_bound hd ht u b c)
  simp only [lap,D,mul_sub]
  rw [integral_sub g ((damp_int hs).mul_const _),integral_mul_const,damp_mass hs]
  field_simp

end PureHeat.Charges
