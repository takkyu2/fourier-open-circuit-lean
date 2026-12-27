module

public import Heat.SweepVolume

/-! Period translations preserve volume and the cut faces are null. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

variable {k : Turns l} {b : Origin l} {A : Set (Frame l)}

theorem deck_volume (k : Turns l) : MeasurePreserving (deck k) volume volume := by
  have p (c : Circle l) : MeasurePreserving (fun u : Circle l => c + u) volume volume :=
    measurePreserving_add_left volume _
  have h : deck k = Prod.map (Prod.map (fun u => (deck k 0).1.1 + u)
      (fun u => (deck k 0).1.2 + u)) id := by
    funext x
    rw [deck_diff k 0 x,sub_zero]
    exact Prod.ext rfl (zero_add x.2)
  rw [h]
  exact ((p _).prod (p _)).prod (MeasurePreserving.id _)

theorem inside_iff : x ∈ inside l ↔ x ∈ sector 0 ∧ fit x := by
  have h : x ∈ sector 0 ↔ x.1.1 0 ∈ Set.Ioo 0 2 ∧ x.1.2 ∈ cube (SitesOf l) := by
    simp only [sector,Set.mem_ofPred_eq,Option.forall,readAngle,Pi.zero_apply,
      Rat.cast_zero,zero_add,Set.mem_Ioo,cube,Gate.unit]
    exact and_congr_left' ⟨fun ⟨a,b⟩ => ⟨by linarith,by linarith⟩,
      fun ⟨a,b⟩ => ⟨by linarith,by linarith⟩⟩
  rw [h,and_assoc];rfl

theorem miss_point (i : SitesOf l) (c : ℝ) :
    ∀ᵐ a : Circle l ∂volume, a i ≠ c := by
  have h : ∀ᵐ t : ℝ ∂volume, t ≠ c := by
    simp [ae_iff]
  exact (Measure.quasiMeasurePreserving_eval (fun _ : SitesOf l => (volume : Measure ℝ)) i).ae h

theorem miss_faces (l : Size d) :
    ∀ᵐ x : Frame l ∂volume, wrap 0 x ∈ sector 0 := by
  suffices ∀ᵐ x : Frame l ∂volume, ∀ i, ∀ k : ℤ, readAngle x i - (0 : Origin l) i ≠ k from
    this.mono fun _ h => interior h
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro k
  cases i with
  | none =>
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (miss_point (l:=l) 0 (2*k)))] with x h
    simp only [readAngle,Pi.zero_apply,Rat.cast_zero,sub_zero]
    intro e; apply h;linarith
  | some j =>
    simpa only [readAngle,Pi.zero_apply,Rat.cast_zero,sub_zero] using
      (show ∀ᵐ x : Frame l ∂volume, x.1.2 j ≠ k from
        Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (miss_point j k)))

end PureHeat.Mechanics
