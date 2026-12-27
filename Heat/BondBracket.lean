module

public import Heat.Routed
public import Heat.Poisson
public import Heat.EnergyGradient

/-! The mechanical Poisson bracket is exactly the observed bond current at all regular states. -/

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

theorem affect (h : i ≠ j) (a : ∀ k, -z.1.1 k = if k = i then (1:ℝ) else 0)
    (w : ℝ) (x : Frame l) :
    cellD w j x z = z.2.1.1.1 j + z.2.1.1.2 j + routed w i j x := by
  simp only [cellD,changeOf,a,source_select _ h,orientation,port,Bool.false_eq_true,↓reduceIte]
  ring

theorem prior (h : i ≠ j) (w : ℝ) (x : Frame l) :
    cellD w j x (da i) = -routed w i j x := by
  have p (k) : -(da i).1.1 k = -(if k = i then (1:ℝ) else 0) := by simp [da,Pi.single_apply]
  have g (b : Bool) : sumAt (geometry l) (fun e => scan w g e x * (-(da i).1.1 e.1)) b j =
      -(if b then routed w i j x else 0) := by
    rw [← source_select b h]
    simp only [sumAt,p,mul_neg,sum_neg_distrib]
  simp only [cellD,changeOf,g]
  simp [orientation,port,da]

theorem exchange (hd : dimensions d) (p : x ∈ model α) (h : i ≠ j) :
    poisson (siteE j ∘ build α) (siteE i ∘ build α) x =
      routed (radius α) i j x - routed (radius α) j i x := by
  let v := vector (siteE i ∘ build α) x
  have a (k) : -v.1.1 k = if k = i then (1:ℝ) else 0 := by
    simp only [v,vector,dual,site_grad hd p,cellD_A,neg_neg,eq_comm (a:=i)]
  rw [poisson,site_grad hd p,affect h a]
  simp only [v,vector,dual,site_grad hd p,cellD_φ,prior h.symm]
  ring

theorem bond_bracket (hd : dimensions d) (p : x ∈ model α) (i : SitesOf l) (j : Fin d) :
    poisson (siteE (geometry l j i) ∘ build α) (siteE i ∘ build α) x =
      edgeJ i j (build α x) := by
  rw [exchange hd p (distinct i j).symm,routed_next,routed_reverse,sub_zero,edge_chart hd p]

end PureHeat.Mechanics
