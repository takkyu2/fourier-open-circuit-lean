module

public import Heat.StrictResponse
public import Heat.RecoverStrength

/-! All thermodynamic compensators and the complete set of achievable responses. -/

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

variable {c : Compensation d} {f : ℝ → ℝ}

theorem lag_iff (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) :
    (∀ t, Tendsto (fun l => lag T h l (c l) t) (volumes d) (𝓝 (f t))) ↔
    ∃ B ≥ 0, Tendsto (strength c) (volumes d) (𝓝 B) ∧ f = adjustedBulk T h B := by
  constructor
  · intro p
    obtain ⟨B,b,k⟩ := drive_of_equal_time hd ht h (p 0)
    exact ⟨B,b,k,funext fun t => tendsto_nhds_unique (p t) (adjusted_limit hd ht h k t)⟩
  rintro ⟨B,_,k,rfl⟩
  exact adjusted_limit hd ht h k

theorem all_costs (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (hs : 0 < s) :
    costs T h s = Set.Ici (bulkOpen T h s) := by
  ext a
  constructor
  · intro p
    change bulkOpen T h s ≤ a
    rw [bulk_open_eq hd ht h hs]
    exact (minimum hd ht h hs).2 (subset_closure p)
  intro p
  have k : 0 ≤ a - bulkOpen T h s := sub_nonneg.mpr p
  let B := (a-bulkOpen T h s) * T^2 / Process.lap s (vLimit d T)
  have v := v_width_pos hd ht hs
  have b : 0 ≤ B := by unfold B;positivity
  have u := all_drives hd ht h s b
  rwa [resolved hd ht h B hs,show B * Process.lap s (vLimit d T) / T^2 =
    a-bulkOpen T h s by unfold B;field_simp,add_sub_cancel] at u

end PureHeat.Charges
