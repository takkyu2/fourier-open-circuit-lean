module

public import Heat.LagLimit

/-! The volume-first minimum is attained with zero drive, also for the closure. -/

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

theorem no_drive (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (s : ℝ) :
    Process.lap s (bulkC T h) ∈ costs T h s := by
  refine ⟨0,⟨0,Eventually.of_forall fun l => by simp⟩,bulkC T h,fun t => ?_,rfl⟩
  simpa only [Pi.zero_apply,lag_zero hd ht] using volume_at hd ht h t

theorem minimum (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (hs : 0 < s) :
    IsLeast (closure (costs T h s)) (Process.lap s (bulkC T h)) := by
  refine ⟨subset_closure (no_drive hd ht h s),?_⟩
  change closure _ ⊆ Set.Ici _
  apply closure_minimal _ isClosed_Ici
  rintro _ ⟨c,hc,f,p,rfl⟩
  exact limit_passive (box:=id) hd ht hs tendsto_id hc p

theorem bulk_open_eq (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (hs : 0 < s) :
    bulkOpen T h s = Process.lap s (bulkC T h) := (minimum hd ht h hs).csInf_eq

theorem full_dc (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) : DC h (bulkOpen T h) := by
  apply dc_of_rate
  intro s hs hu
  rw [bulk_open_eq hd ht h hs]
  exact bulk_rate hd ht h hs hu

end PureHeat.Charges
