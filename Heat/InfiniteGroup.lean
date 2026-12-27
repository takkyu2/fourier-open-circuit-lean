module

public import Heat.InfiniteClock
public import Heat.CountableSchedule

/-! The autonomous dynamics on the whole lattice satisfies the group law on one set of paths. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {K J : Finset (Sites d)}

theorem mesh_rebase (hd : dimensions d) (a : Heights (axes d)) (t r u : ℝ) :
    mesh (axes d) (sweep t a).1 r u =
      mesh (axes d) a.1 (t+r) (t+u) := by
  have p := (sweep t a).2.spacing hd
  have q := a.2.spacing hd
  unfold mesh
  have e {r u : ℝ} (h : r ≤ u) :
      route (wiring (axes d)) (phase d (sweep t a).1) r u =
        route (wiring (axes d)) (phase d a.1) (t+r) (t+u) := by
    refine byIntervals (fun r u =>
      route (wiring (axes d)) (phase d (sweep t a).1) r u =
        route (wiring (axes d)) (phase d a.1) (t+r) (t+u)) ?_ ?_ h
    · intro r u g k
      rw [p.run g k,q.run (t:=t+r) (u:=t+u) (by linarith) (by linarith),active_rebase]
    · intro r u v _ _ g k
      ext1 x
      rw [← p.via r u v x,g,k,q.via]
  rcases le_total r u with h|h
  · exact e h
  · ext1 x
    have k := p.via r u r x
    rw [e h,p.route_self] at k
    have b := congrArg (route (wiring (axes d)) (phase d a.1) (t+r) (t+u)) k
    rw [q.via,q.route_self] at b
    exact b

theorem act_add (hd : dimensions d) (x : Field d) (t u : ℝ) :
    act u (act t x) = act (t+u) x := by
  simp only [act,sweep_via,mesh_rebase hd,add_zero]
  exact congrArg (fun y => (sweep (t+u) x.1,y)) ((x.1.2.spacing hd).via 0 t (t+u) x.2)

theorem act_zero (hd : dimensions d) {x : Field d} (p : x.1.1 0 ∈ Set.Ioo (0:ℝ) 2) :
    act 0 x = x := by
  simp only [act,sweep_start p,mesh,(x.1.2.spacing hd).route_self]

end PureHeat.Bulk
