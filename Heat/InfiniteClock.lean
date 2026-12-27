module

public import Heat.ClockGauge
public import Heat.BulkModel

/-! Rotating all heights in the infinite field renumbers the clock centers. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {K J : Finset (Sites d)}

open Charges (tick_repeat tick_turn tick_fix)
variable {a : Heights (axes d)}

theorem sweep_via (t u : ℝ) (a : Heights (axes d)) : sweep u (sweep t a) = sweep (t+u) a := by
  apply Subtype.ext
  ext i
  simp only [sweep,PL.move_at,tick_repeat]
  simp only [PL.move,Pi.add_apply,sub_add_eq_sub_sub]
  ring

theorem sweep_start (ha : a.1 0 ∈ Set.Ioo (0:ℝ) 2) : sweep 0 a = a := by
  apply Subtype.ext
  ext i
  simp [sweep,PL.move,tick_fix _ ha]

theorem sweep_height (a : Heights (axes d)) (t : ℝ) :
    ∃ n : ℤ, ∀ i, (sweep t a).1 i = a.1 i - t - (n:ℝ)*2 := by
  obtain ⟨n,h⟩ := tick_turn (a.1 0-t)
  refine ⟨n,fun i => ?_⟩
  simp only [sweep,PL.move,Pi.add_apply,h]
  ring

theorem phase_rebase (a : Heights (axes d)) (t : ℝ) :
    ∃ n : ℤ, ∀ e : Links (Sites d) d, phase d (sweep t a).1 e =
      phase d a.1 e - t - n := by
  obtain ⟨n,h⟩ := sweep_height a t
  refine ⟨n*2,fun e => ?_⟩
  rw [phase,phase,h]
  push_cast; ring

theorem active_rebase (a : Heights (axes d)) (t r u : ℝ) :
    active (phase d (sweep t a).1) r u = active (phase d a.1) (t+r) (t+u) := by
  obtain ⟨n,h⟩ := phase_rebase a t
  ext e
  constructor
  · rintro ⟨k,hk,hj⟩
    rw [h] at hk hj
    exact ⟨k-n,by push_cast; linarith,by push_cast; linarith⟩
  · rintro ⟨k,hk,hj⟩
    exact ⟨k+n,by rw [h];push_cast;linarith,by rw [h];push_cast;linarith⟩


end PureHeat.Bulk
