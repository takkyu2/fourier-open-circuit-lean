module

public import Heat.Darboux

/-! The unique Hamilton vector on the entire chart. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

theorem form_dφ (x : Frame l) (i : SitesOf l) : form x (dφ i) = -x.2.1.1.2 i := by
  simp [form,skew,dφ,Pi.single_apply]

theorem form_dA (x : Frame l) (i : SitesOf l) : form x (dA i) = -x.1.1 i := by
  simp [form,skew,dA,Pi.single_apply]

theorem form_dB (x : Frame l) (i : SitesOf l) : form x (dB i) = x.1.2 i := by
  simp [form,skew,dB,Pi.single_apply]

theorem form_du (x : Frame l) (e : Wire l) : form x (du e) = -x.2.1.2.2 e := by
  simp [form,skew,du,Pi.single_apply]

theorem form_dv (x : Frame l) (e : Wire l) : form x (dv e) = x.2.1.2.1 e := by
  simp [form,skew,dv,Pi.single_apply]

theorem form_dL (x : Frame l) (b : MainEdge l) : form x (dL b) = -x.2.2.2 b := by
  simp [form,skew,dL,Pi.single_apply]

theorem form_dR (x : Frame l) (b : MainEdge l) : form x (dR b) = x.2.2.1 b := by
  simp [form,skew,dR,Pi.single_apply]

theorem nondegenerate (x y : Frame l) (p : ∀ v, form x v = form y v) : x = y := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    (Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      (Prod.ext (funext fun e => ?_) (funext fun e => ?_)))
      (Prod.ext (funext fun b => ?_) (funext fun b => ?_)))
  · simpa only [form_dA,neg_inj] using p (dA i)
  · simpa only [form_dB] using p (dB i)
  · simpa only [form_da] using p (da i)
  · simpa only [form_dφ,neg_inj] using p (dφ i)
  · simpa only [form_dv] using p (dv e)
  · simpa only [form_du,neg_inj] using p (du e)
  · simpa only [form_dR] using p (dR b)
  · simpa only [form_dL,neg_inj] using p (dL b)

theorem hamiltonian (v x : Frame l) :
    (∀ w, form v w = fderiv ℝ H x w) ↔ v = wind l := by
  simp only [derivative_H]
  exact ⟨fun p => nondegenerate v _ (fun w => (p w).trans (wind_form w).symm),
    fun p => p.symm ▸ wind_form⟩

end PureHeat.Mechanics
