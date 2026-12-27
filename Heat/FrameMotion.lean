module

public import Heat.ProfileFrame
public import Heat.AlongOrbit

/-! In full canonical coordinates the equilibrium action is the actual Hamiltonian motion. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics

open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Gibbs Stats
variable {m U : ℝ} {P : SitesOf l → ℝ}

open Charges (rename phi rotate advance)

theorem motion_meas (hd : dimensions d) (l : Size d) (t : ℝ) :
    Measurable (motion (l:=l) t) := by
  have h := (asLift_meas l).comp (show Measurable (fun x : Frame l => x.1.1) by fun_prop)
  have k := measurable_subtype_coe.comp ((Charges.rotate_mp l t).measurable.comp h)
  have g := (mesh_env hd (geometry l) 0 t).comp (measurable_fst.comp (extract_meas l))
  exact (k.prodMk (by unfold Int.fract;fun_prop)).prodMk (g.prodMk (by fun_prop))

theorem motion_exact (h : short (geometry l) x.1.1) (t : ℝ) :
    motion t x = wrap 0 (evolve x t) := by
  have e : asLift x.1.1 = ⟨x.1.1,h⟩ := Subtype.ext (asLift_val h)
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · rw [wrap_evolve h]
    simp only [motion,e]
  · funext i
    simp only [motion,wrap,deck,laps,readAngle,evolve_second,Int.fract,Pi.zero_apply,Rat.cast_zero,
      sub_zero]
  · change mesh (geometry l) (asLift x.1.1).1 0 t x.2.1 = (evolve x t).2.1
    rw [evolve_gas,asLift_val h]
  exact (congrArg Prod.snd (move_gas (go 0 t x) t)).symm

theorem deployed_turn (a : Lift l) (t : ℝ) (z : Drum l) :
    deploy (rotate t a).1 z = deploy a.1 z := by
  have b : broad (rotate t a).1 = broad a.1 := by
    funext j
    simp only [broad,jumpDist,rotate,Charges.reset,PL.move,Pi.add_apply,add_sub_add_right_eq_sub]
  rw [deploy,deploy,b]

theorem phi_turn (z : Charges.Env l) (t : ℝ) (i : SitesOf l) :
    Int.fract (phi z i + t) = phi (rename t z) i := by
  obtain ⟨n,h⟩ := Charges.phase_congr z t i
  have e : Int.fract (phi (rename t z) i) = phi (rename t z) i := by
    rw [phi,Int.fract_fract]
  rw [← e,h,Int.fract_add_intCast]

theorem coordinates_time (t : ℝ) (z : Box l) :
    motion t (coordinates z) = coordinates (advance t z) := by
  have e : asLift z.1.1.1 = z.1.1 := Subtype.ext (asLift_val z.1.1.2)
  have q : (fun i => Int.fract (phi z.1 i + t)) = phi (rename t z.1) := funext (phi_turn _ _)
  simp only [motion,coordinates,advance,e,q,rename,deployed_turn,Charges.path]

end PureHeat.Mechanics
