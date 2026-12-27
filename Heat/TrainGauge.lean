module

public import Heat.Autonomous

/-! Instantaneous physical currents in the autonomous coordinates. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

theorem tone_rebase (a : Lift l) (f : ℝ → ℝ) (e : Links (SitesOf l) d) (t u : ℝ) :
    tone (phase d (rotate t a).1) f u e = tone (phase d a.1) f (t+u) e := by
  obtain ⟨n,h⟩ := phase_rebase a t
  unfold tone
  refine sum_bij' (fun m _ => m-n) (fun m _ => m+n) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_returns,Set.mem_Ioc,h] at hm
    rw [mem_returns,Set.mem_Ioc]
    push_cast; constructor <;> linarith
  · intro m hm
    rw [mem_returns,Set.mem_Ioc] at hm
    rw [mem_returns,Set.mem_Ioc,h]
    push_cast; constructor <;> linarith
  · intros; omega
  · intros; omega
  · intros; congr 1; rw [h]; push_cast; ring

theorem train_rebase (hd : dimensions d) (a : Lift l) (f : ℝ → ℝ)
    (e : Links (SitesOf l) d) (t u : ℝ) (x : Gas l) :
    train (wiring (geometry l)) (phase d (rotate t a).1) f e u u x =
      train (wiring (geometry l)) (phase d a.1) f e (t+u) (t+u) x := by
  rw [Band.sample ((rotate t a).2.spacing hd),Band.sample (a.2.spacing hd),tone_rebase]
  have h := mesh_rebase hd a t u (u-eps)
  rw [← add_sub_assoc] at h
  unfold mesh at h
  rw [h]

theorem energy_rebase (hd : dimensions d) (a : Lift l) (i : SitesOf l)
    (t u : ℝ) (x : Gas l) (b : Bool) :
    component (geometry l) (rotate t a).1 b i u x = component (geometry l) a.1 b i (t+u) x := by
  simp only [component,partialFlow,train_rebase hd]

theorem rate_rebase (hd : dimensions d) (a : Lift l) (i : SitesOf l)
    (t u : ℝ) (x : Gas l) (b : Bool) :
    Lattice.rate (geometry l) (rotate t a).1 b i u x =
      Lattice.rate (geometry l) a.1 b i (t+u) x := by
  simp only [Lattice.rate,Band.current,train_rebase hd]

end PureHeat.Charges
