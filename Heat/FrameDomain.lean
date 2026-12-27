module

public import Heat.Darboux

/-! Open regular coordinates for each physical bond rectangle and each gate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

theorem broad_pos (a : SitesOf l → ℝ) (b : MainEdge l) : 0 < broad a b := Real.exp_pos _

theorem broad_cont (h : short (geometry l) a) (b : MainEdge l) :
    ContinuousAt (fun q => broad q b) a := by
  have q (v) : jumpDist v b = v (geometry l b.2 b.1) - v b.1 := rfl
  have p : |jumpDist a b| < 1/64 := h _ _
  have k : (1/64 : ℝ)^2 - jumpDist a b ^ 2 ≠ 0 := by
    nlinarith [abs_nonneg (jumpDist a b),sq_abs (jumpDist a b)]
  have m : Continuous (fun v => jumpDist v b ^ 2) := by simp_rw [q]; fun_prop
  exact (m.continuousAt.div (continuousAt_const.sub m.continuousAt) k).neg.rexp

theorem legal_open (l : Size d) : IsOpen {ξ : Gas l | legal ξ} := by
  simp only [legal,Set.ofPred_and,Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun _ =>
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_iInter_of_finite fun _ => (isOpen_Ioo.preimage (by fun_prop)).inter
        (isOpen_Ioo.preimage (by fun_prop)))

theorem clearBox_open (l : Size d) : IsOpen (clearBox l) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x p
  have h : ∀ᶠ y : Frame l in 𝓝 x, short (geometry l) y.1.1 :=
    ((short_open _).preimage (continuous_fst.fst)).mem_nhds p.1
  have g (b : MainEdge l) : ∀ᶠ y : Frame l in 𝓝 x,
      y.2.2.1 b ∈ Set.Ioo 0 (broad y.1.1 b) ∧ y.2.2.2 b ∈ Gate.unit := by
    have u : Continuous (fun y : Frame l => y.2.2.1 b) := by fun_prop
    have v : Continuous (fun y : Frame l => y.2.2.2 b) := by fun_prop
    have m := (broad_cont p.1 b).comp (f:=fun y : Frame l => y.1.1) (by fun_prop)
    exact ((u.continuousAt.eventually (lt_mem_nhds (p.2 b).1.1)).and
      (u.continuousAt.eventually_lt m (p.2 b).1.2)).and
        (v.continuousAt.eventually (isOpen_Ioo.mem_nhds (p.2 b).2))
  exact h.and (eventually_all.mpr g)

end PureHeat.Mechanics
