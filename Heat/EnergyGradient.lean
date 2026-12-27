module

public import Heat.ShareGradient

/-! Ordinary derivatives of the energy on every chart of the manifold. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {k m : Turns l} {b : Origin l}

variable {α β : Index l} {p q : State l}

def cellD (w : ℝ) (i : SitesOf l) (x v : Frame l) :=
  changeOf w false i x v + changeOf w true i x v

theorem smooth_part (hd : dimensions d) (p : x ∈ model α) (o : Bool) (i : SitesOf l) :
    ContDiffAt ℝ (⊤ : ℕ∞) (partE o i ∘ build α) x :=
  (smooth_share p.1 _ _).congr_of_eventuallyEq
    (((model_open α).eventually_mem p).mono fun _ h => part_chart hd h o i)

theorem smooth_site (hd : dimensions d) (p : x ∈ model α) (i : SitesOf l) :
    ContDiffAt ℝ (⊤ : ℕ∞) (siteE i ∘ build α) x :=
  (smooth_part hd p false i).add (smooth_part hd p true i)

theorem smooth_edge (hd : dimensions d) (p : x ∈ model α) (i : SitesOf l) (j : Fin d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (edgeJ i j ∘ build α) x :=
  (smooth_scan p.1 (g_smooth ⊤) _).congr_of_eventuallyEq
    (((model_open α).eventually_mem p).mono fun _ h => edge_chart hd h i j)

theorem part_grad (hd : dimensions d) (p : x ∈ model α) (o : Bool) (i : SitesOf l) (v : Frame l) :
    fderiv ℝ (partE o i ∘ build α) x v = changeOf (radius α) o i x v := by
  have k : (partE o i ∘ build α) =ᶠ[𝓝 x] share (radius α) o i :=
    ((model_open α).eventually_mem p).mono fun _ h => part_chart hd h o i
  rw [k.fderiv_eq,dshare p.1]

theorem site_grad (hd : dimensions d) (p : x ∈ model α) (i : SitesOf l) (v : Frame l) :
    fderiv ℝ (siteE i ∘ build α) x v = cellD (radius α) i x v := by
  have r := (smooth_part hd p false i).differentiableAt (by simp)
  have s := (smooth_part hd p true i).differentiableAt (by simp)
  change fderiv ℝ ((partE false i ∘ build α) + (partE true i ∘ build α)) x v = _
  rw [fderiv_add r s,add_apply,part_grad hd p,part_grad hd p]
  rfl

theorem cellD_A (w : ℝ) (i j : SitesOf l) (x : Frame l) :
    cellD w i x (dA j) = if i = j then 1 else 0 := by
  simp [cellD,changeOf,sumAt,port,dA,Pi.single_apply]

theorem cellD_φ (w : ℝ) (i j : SitesOf l) (x : Frame l) :
    cellD w i x (dφ j) = 0 := by
  simp [cellD,changeOf,sumAt,port,dφ]

end PureHeat.Mechanics
