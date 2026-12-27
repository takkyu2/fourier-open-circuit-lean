module

public import Heat.LiftedPhase

/-! The heat and displacement processes are actual orbits under the autonomous map. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

def disp (i : SitesOf l) (t : ℝ) (x : Box l) :=
  displ (geometry l) x.1.1.1 i t (state x)

theorem hot_via (hd : dimensions d) (h : Fin d → ℝ) (x : Box l) (t u : ℝ) :
    hot h u l (advance t x) = hot h (t+u) l x := by
  change J (geometry l) (rotate t x.1.1).1 h u
    (mesh (geometry l) (rotate t x.1.1).1 0 u (path 0 t x.1 x.2)) = _
  rw [mesh_rebase hd,add_zero]
  have g : mesh (geometry l) x.1.1.1 t (t+u) (path 0 t x.1 x.2) =
      path 0 (t+u) x.1 x.2 := path_via hd _ _ _ _ _
  rw [g]
  simp only [hot,heat,Lattice.path,state,J,flux,Band.current,train_rebase hd,path,mesh]

theorem raised_path (hd : dimensions d) (t u : ℝ) (x : Box l) :
    mesh (geometry l) (rotate t x.1.1).1 0 u (path 0 t x.1 x.2) =
      mesh (geometry l) x.1.1.1 0 (t+u) x.2 := by
  rw [mesh_rebase hd,add_zero]
  exact path_via hd x.1 x.2 0 t (t+u)

theorem disp_via (hd : dimensions d) (i : SitesOf l) (x : Box l) (t u : ℝ) :
    disp i u (advance t x) = disp i (t+u) x := by
  simp only [disp,displ,state,advance,oscillatorX]
  simp only [show (rename t x.1).1 = rotate t x.1.1 from rfl,raised_path hd,
    energy_rebase hd,phase_add (spinX_period _)]

theorem velocity_via (hd : dimensions d) (i : SitesOf l) (x : Box l) (t u : ℝ) :
    velocity i u (advance t x) = velocity i (t+u) x := by
  have e : safe (path 0 t x.1 x.2) ↔ safe x.2 := by
    refine ⟨fun p => ?_,path_safe hd x.1 0 t⟩
    have k := path_safe hd x.1 t 0 p
    rwa [path_via hd,path_self hd] at k
  simp only [velocity,vel,state,advance,e,speed]
  simp only [show (rename t x.1).1 = rotate t x.1.1 from rfl,raised_path hd,
    energy_rebase hd,rate_rebase hd,phase_add (spinV_period _ _)]

  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end PureHeat.Charges
