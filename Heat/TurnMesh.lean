module

public import Heat.DeckClock

/-! Physical section coordinates are equivariant under all deck transformations. -/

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

theorem offset_active (a : SitesOf l → ℝ) (s t u : ℝ) :
    active (phase d (clockOffset s a)) t u = active (phase d a) (s+t) (s+u) := by
  ext e
  apply exists_congr
  intro n
  rw [phase_offset, Set.mem_Ioc,Set.mem_Ioc]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem same_mesh {b : SitesOf l → ℝ} (hd : dimensions d)
    (p : short (geometry l) a) (q : short (geometry l) b)
    (h : ∀ t u, active (phase d a) t u = active (phase d b) (s+t) (s+u)) (t u : ℝ) :
    mesh (geometry l) a t u = mesh (geometry l) b (s+t) (s+u) := by
  have k := p.spacing hd
  have g := q.spacing hd
  unfold mesh
  have m {r v : ℝ} (rv : r ≤ v) :
      route (wiring (geometry l)) (phase d a) r v =
        route (wiring (geometry l)) (phase d b) (s+r) (s+v) := by
    refine byIntervals (fun r v =>
      route (wiring (geometry l)) (phase d a) r v =
      route (wiring (geometry l)) (phase d b) (s+r) (s+v)) ?_ ?_ rv
    · intro r v e f
      rw [k.run e f,g.run (t:=s+r) (u:=s+v) (by linarith) (by linarith),h]
    intro r v w _ _ a₁ a₂
    funext z
    rw [← k.via r v w z,a₁,a₂,g.via]
  rcases le_total t u with a|a
  · exact m a
  funext x
  have v := k.via t u t x
  rw [m a,k.route_self] at v
  have y := congrArg (route (wiring (geometry l)) (phase d b) (s+t) (s+u)) v
  rw [g.via,g.route_self] at y
  exact y

theorem same_mesh_deck (hd : dimensions d) (p : short (geometry l) x.1.1)
    (k : Turns l) (t u : ℝ) :
    mesh (geometry l) (deck k x).1.1 t u = mesh (geometry l) x.1.1 t u := by
  have v : short (geometry l) (deck k x).1.1 := short_offset p ((k none:ℝ)*2)
  simpa only [zero_add] using same_mesh (s:=0) hd v p
    (fun t u => by rw [deck_active,zero_add,zero_add]) t u

theorem deck_go (hd : dimensions d) (p : short (geometry l) x.1.1)
    (k : Turns l) (t u : ℝ) :
    go t u (deck k x) = deck k (go t u x) := by
  rw [go,same_mesh_deck hd p]
  rfl

theorem wrap_go (hd : dimensions d) (p : short (geometry l) x.1.1)
    (b : Origin l) (t u : ℝ) :
    go t u (wrap b x) = wrap b (go t u x) :=
  deck_go hd p (laps b x) t u

theorem read_go (t u : ℝ) (x : Frame l) (i) :
    readAngle (go t u x) i = readAngle x i := by cases i <;> rfl

theorem sector_go (t u : ℝ) (x : Frame l) (b : Origin l) :
    go t u x ∈ sector b ↔ x ∈ sector b := by
  simp only [sector,Set.mem_ofPred_eq,read_go]

end PureHeat.Mechanics
