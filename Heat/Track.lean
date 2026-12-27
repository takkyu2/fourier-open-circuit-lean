module

public import Heat.BackAtom

/-! The actual intercell transfer as a difference of tags on the two raw cuts. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}

def onTrack (b : Moves X d) (a : X → ℝ) (e : Links X d) (r : ℝ) (z : PhaseSpace X d) :=
  transfer (wiring b) e (mesh b a 0 (r-eps) z)

theorem track_split (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (he : e ∈ inside a d r) (z : PhaseSpace X d) :
    onTrack b a e r z = T^2 *
      (tag T (A (wiring b) e) (mesh b a 0 (r-eps) z) -
       tag T (A (wiring b) e) (mesh b a 0 (r+eps) z)) := by
  let w := wiring b
  have hs := ha.spacing hd
  have eq := (matching hd ha r).get_update (mesh b a 0 (r-eps) z) Gate.scatter he
  unfold inside at eq
  rw [← hs.run (by linarith [eps_pos]) (eps_step r)] at eq
  unfold mesh at eq
  rw [hs.via] at eq
  have e₀ : value (A w e) (mesh b a 0 (r+eps) z) =
      (output w e (mesh b a 0 (r-eps) z)).1 := congrArg (fun y => y.1.1) eq
  change value (A w e) (mesh b a 0 (r-eps) z) - _ = _
  unfold tag
  rw [e₀]
  field_simp
  ring

variable [Fintype X]

theorem path_factor (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ)
    (r : ℝ) (z : PhaseSpace X d) :
    path b a h r z = ∑ e, multiplier h a r e * onTrack b a e r z :=
  fromCut_eq hd ha h 0 r z

theorem track_lp (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (e : Links X d) (r : ℝ) :
    MemLp (onTrack b a e r) 2 (thermal X d T) :=
  (transfer_L2 _ _ ht).comp_measurePreserving ((ha.spacing hd).mp ht _ _)

theorem tag_path (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (i : Port X) (u t : ℝ) :
    cov (thermal X d T) (fun z => tag T i (mesh b a 0 u z)) (path b a h t) =
      cov (thermal X d T) (tag T i) (fromCut b a h u t) := by
  have p : Measurable (tag T i : PhaseSpace X d → ℝ) := by unfold tag;fun_prop
  have q := (J_stats hd ha ht h t).1.comp (mesh_meas hd ha u t)
  rw [← cov_push ((ha.spacing hd).mp ht 0 u) p (show Measurable (fromCut b a h u t) from q)]
  simp only [fromCut,mesh,(ha.spacing hd).via]
  rfl

end PureHeat.Reply
