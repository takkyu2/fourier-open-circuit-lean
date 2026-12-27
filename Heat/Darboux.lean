module

public import Heat.PhysicalCurrents
public import Heat.Shield

/-! Full canonical coordinates, including the wall rectangles. The first lifted angle is a = -θ. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

theorem wind_form (v : Frame l) : form (wind l) v = H v := by
  simp [form,H,Circuit.energy,wind,skew]

def Hlinear (l : Size d) : Frame l →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (show Frame l →ₗ[ℝ] ℝ from
      { toFun := H
        map_add' := by
          intro x y
          simp only [H,Circuit.energy,Prod.fst_add,Prod.snd_add,Pi.add_apply,← sum_add_distrib]
          apply sum_congr rfl
          intros
          ring
        map_smul' := by
          intro t x
          simp [H,Circuit.energy,mul_add,mul_sum] })

theorem derivative_H (x v : Frame l) : fderiv ℝ H x v = H v := by
  change fderiv ℝ (Hlinear l) x v = _
  rw [(Hlinear l).hasFDerivAt.fderiv]
  rfl

theorem H_smooth (l : Size d) : ContDiff ℝ ⊤ (H (l:=l)) := (Hlinear l).contDiff

def da (i : SitesOf l) : Frame l := ((Pi.single i 1,0),0,0)
def dφ (i : SitesOf l) : Frame l := ((0,Pi.single i 1),0,0)
def dA (i : SitesOf l) : Frame l := (0,((Pi.single i 1,0),0),0)
def dB (i : SitesOf l) : Frame l := (0,((0,Pi.single i 1),0),0)
def du (e : Wire l) : Frame l := (0,(0,(Pi.single e 1,0)),0)
def dv (e : Wire l) : Frame l := (0,(0,(0,Pi.single e 1)),0)
def dL (b : MainEdge l) : Frame l := (0,0,(Pi.single b 1,0))
def dR (b : MainEdge l) : Frame l := (0,0,(0,Pi.single b 1))

theorem form_da (x : Frame l) (i : SitesOf l) : form x (da i) = x.2.1.1.1 i := by
  simp [form,skew,da,Pi.single_apply]

end PureHeat.Mechanics
