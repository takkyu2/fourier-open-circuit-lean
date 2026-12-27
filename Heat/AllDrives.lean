module

public import Heat.DriveStrength

/-! Every uniform drive, or array of the same limiting strength, has all lag and response limits. -/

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

def uniformDrive (d : ℕ) (a : ℝ) : Compensation d := fun _ _ => a

theorem uniform_strength (d : ℕ) (a : ℝ) (l : Size d) :
    strength (uniformDrive d a) l = a^2 := by
  simp only [strength,uniformDrive,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (vol_pos l).ne'

variable {c : Compensation d}

theorem adjusted_limit (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    (p : Tendsto (strength c) (volumes d) (𝓝 B)) (t : ℝ) :
    Tendsto (fun l => lag T h l (c l) t) (volumes d) (𝓝 (adjustedBulk T h B t)) := by
  simp_rw [lag_decomp hd ht]
  exact (volume_at hd ht h t).add ((strength_limit hd ht t p).div_const _)

theorem adjusted_frequency (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    (p : Tendsto (strength c) (volumes d) (𝓝 B)) (hs : 0 < s) :
    Tendsto (fun l => Process.lap s (lag T h l (c l))) (volumes d)
      (𝓝 (Process.lap s (adjustedBulk T h B))) :=
  lag_transform (box:=id) hd ht hs tendsto_id (strength_finite p) (adjusted_limit hd ht h p)

theorem all_drives (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ)
    (s : ℝ) (p : 0 ≤ B) : Process.lap s (adjustedBulk T h B) ∈ costs T h s := by
  let c := uniformDrive d (Real.sqrt B)
  have k : Tendsto (strength c) (volumes d) (𝓝 B) := by
    simp only [c,show strength (uniformDrive d (Real.sqrt B)) =
      (fun _ => B) from funext fun l => (uniform_strength d _ l).trans (Real.sq_sqrt p)]
    exact tendsto_const_nhds
  exact ⟨c,strength_finite k,_,adjusted_limit hd ht h k,rfl⟩

end PureHeat.Charges
