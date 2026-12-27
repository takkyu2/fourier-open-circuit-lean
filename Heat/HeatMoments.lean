module

public import Heat.CurrentMoments

/-! Uniform heat current bounds on the full Gibbs space. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

theorem heat_slice (hd : dimensions d) (ht : 0 < T)
    (hb : ∀ y, |g y| ≤ B) (h : Fin d → ℝ) (t : ℝ) (a : Lift l) :
    MemLp (heat (geometry l) a.1 h t) 2 (lawX (SitesOf l) d T) ∧
    ms (lawX (SitesOf l) d T) (heat (geometry l) a.1 h t) ≤
      B^2 * scale (SitesOf l) T h := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have m : MeasurePreserving Prod.fst (lawX (SitesOf l) d T) (law T l) := measurePreserving_fst
  have k := Process.slice_meas (path_joint hd a.2 h) t
  refine ⟨(path_L2 hd a.2 ht h t).comp_measurePreserving m,?_⟩
  unfold heat
  rw [ms_push m k]
  exact path_ms hd a.2 ht h hb t

theorem hot_sq (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (t : ℝ) (l : Size d) :
    Square T (hot h t l) := by
  obtain ⟨_,_,hb⟩ := g_bound
  exact (lift_sq (F:=fun a => heat (geometry l) a.1 h t) ht (hot_joint hd h t l)
    (heat_slice hd ht hb h t)).1

theorem hot_budget (hd : dimensions d) (ht : 0 < T) (hb : ∀ y, |g y| ≤ B)
    (h : Fin d → ℝ) (t : ℝ) (l : Size d) :
    sqV T (hot h t l) ≤ B^2*(T^2 * normSq h) := by
  rw [sqV,div_le_iff₀ (vol_pos l)]
  have m := (lift_sq (F:=fun a => heat (geometry l) a.1 h t) ht (hot_joint hd h t l)
    (heat_slice hd ht hb h t)).2
  exact m.trans_eq (by unfold scale volumeOf;ring)

end PureHeat.Charges
