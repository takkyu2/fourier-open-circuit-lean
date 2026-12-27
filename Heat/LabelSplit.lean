module

public import Heat.Darboux

/-! Separate all relative phases from all normalized left and right bond coordinates. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Charges (Labels Env Mark)
open Gate (coin)

abbrev Triple (l : Size d) := SitesOf l ⊕ MainEdge l ⊕ MainEdge l

def labelIndex (l : Size d) : Triple l → SitesOf l × Fin (2*d+1)
  | .inl i => (i,0)
  | .inr (.inl b) => (b.1,leftIndex b.2)
  | .inr (.inr b) => (b.1,rightIndex b.2)

def splitter (l : Size d) : Triple l ≃ SitesOf l × Fin (2*d+1) := by
  refine Equiv.ofBijective (labelIndex l) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · rintro (i|⟨i,j⟩|⟨i,j⟩) (k|⟨k,r⟩|⟨k,r⟩) <;>
      simp [labelIndex,leftIndex,rightIndex]
    all_goals intro _ h;exact Fin.succ_ne_zero _ h.symm
  simp [Triple,MainEdge]
  ring

theorem split_mp (l : Size d) :
    MeasurePreserving splitLabels (Charges.labelLaw l)
      ((stream (SitesOf l)).prod ((stream (MainEdge l)).prod (stream (MainEdge l)))) := by
  let E := (MeasurableEquiv.curry (SitesOf l) (Fin (2*d+1)) ℝ).symm
  have h : MeasurePreserving E (Charges.labelLaw l) (stream (SitesOf l × Fin (2*d+1))) :=
    ⟨E.measurable,Measure.infinitePi_map_curry_symm (fun _ _ => coin)⟩
  have g := (measurePreserving_piCongrLeft (fun _ => coin) (splitter l)).symm
  have p := measurePreserving_sumPiEquivProdPi (fun _ : Triple l => coin)
  have q := measurePreserving_sumPiEquivProdPi (fun _ : MainEdge l ⊕ MainEdge l => coin)
  simp only [stream,Measure.infinitePi_eq_pi] at h ⊢
  exact (((MeasurePreserving.id _).prod q).comp (p.comp g)).comp h

end PureHeat.Mechanics
