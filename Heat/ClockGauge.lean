module

public import Heat.PerVolume

/-! Returning to a common height cell just renumbers the collision times. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

theorem tick_turn (t : ℝ) : ∃ n : ℤ, tickMod t = t - (n:ℝ)*2 := by
  exact ⟨⌊t/2⌋,by unfold tickMod Int.fract;ring⟩

theorem tick_repeat (s t : ℝ) : tickMod (tickMod s-t) = tickMod (s-t) := by
  obtain ⟨n,h⟩ := tick_turn s
  rw [h,sub_right_comm,← zsmul_eq_mul,tick_period.sub_zsmul_eq]

theorem rotate_via (t u : ℝ) (a : Lift l) : rotate u (rotate t a) = rotate (t+u) a := by
  apply Subtype.ext
  ext i
  simp only [rotate,reset,PL.move_at,tick_repeat]
  simp only [PL.move,Pi.add_apply,sub_add_eq_sub_sub]
  ring

theorem rotate_start (ha : a.1 0 ∈ Set.Ioo (0:ℝ) 2) : rotate 0 a = a := by
  apply Subtype.ext
  ext i
  simp [rotate,reset,PL.move,tick_fix _ ha]

theorem rotate_height (a : Lift l) (t : ℝ) :
    ∃ n : ℤ, ∀ i, (rotate t a).1 i = a.1 i - t - (n:ℝ)*2 := by
  obtain ⟨n,h⟩ := tick_turn (a.1 0-t)
  refine ⟨n,fun i => ?_⟩
  simp only [rotate,reset,PL.move,Pi.add_apply,h]
  ring

theorem phase_rebase (a : Lift l) (t : ℝ) :
    ∃ n : ℤ, ∀ e : Links (SitesOf l) d, phase d (rotate t a).1 e =
      phase d a.1 e - t - n := by
  obtain ⟨n,h⟩ := rotate_height a t
  refine ⟨n*2,fun e => ?_⟩
  rw [phase,phase,h]
  push_cast; ring

theorem active_rebase (a : Lift l) (t r u : ℝ) :
    active (phase d (rotate t a).1) r u = active (phase d a.1) (t+r) (t+u) := by
  obtain ⟨n,h⟩ := phase_rebase a t
  ext e
  constructor
  · rintro ⟨k,hk,hj⟩
    rw [h] at hk hj
    exact ⟨k-n,by push_cast; linarith,by push_cast; linarith⟩
  · rintro ⟨k,hk,hj⟩
    exact ⟨k+n,by rw [h];push_cast;linarith,by rw [h];push_cast;linarith⟩

end PureHeat.Charges
