module

public import Heat.VelocityBand
public import Heat.StretchSpectrum

/-! The stretch block is coercive for positive width but tends to zero in DC. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

open Process

open Spatial (speedObs)

open Real

theorem v_response (hd : dimensions d) (ht : 0 < T) (hs : 0 < s) :
    s^2 * Process.damp s (3/4) * (T/π) / 4 ≤ Process.lap s (vLimit d T) ∧
    Process.lap s (vLimit d T) ≤ s * (T/π) := by
  have k : Tendsto (fun l => Process.lap s (vCorr T (0 : SitesOf l)))
      (volumes d) (𝓝 (Process.lap s (vLimit d T))) := by
    obtain ⟨D,p⟩ := v_bound hd ht
    rw [tendsto_iff_seq_tendsto]
    intro L hL
    exact transform_limit (F:=fun n => vCorr T (0 : SitesOf (L n))) hs
      (fun n => v_meas hd ht (L n)) (fun n => p (L n)) (fun t => (v_tendsto hd ht t).comp hL)
  exact ⟨ge_of_tendsto k (Eventually.of_forall fun _ => v_finite_lower hd ht hs _),
    le_of_tendsto k (Eventually.of_forall fun _ => v_finite_upper hd ht hs _)⟩

theorem v_width_pos (hd : dimensions d) (ht : 0 < T) (hs : 0 < s) :
    0 < Process.lap s (vLimit d T) :=
  lt_of_lt_of_le (b:=s^2 * Process.damp s (3/4) * (T/π) / 4)
    (by unfold Process.damp; positivity) (v_response hd ht hs).1

theorem v_dc (hd : dimensions d) (ht : 0 < T) :
    Tendsto (fun s => Process.lap s (vLimit d T)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => s * (T/π)) (𝓝[>] 0) (𝓝 0) := by
    have q : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using q.mul_const (T/π)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.mono self_mem_nhdsWithin fun _ hs => (v_width_pos hd ht hs).le)
    (Eventually.mono self_mem_nhdsWithin fun _ hs => (v_response hd ht hs).2)

end PureHeat.Charges
