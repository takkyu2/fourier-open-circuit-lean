module

public import Heat.ClockGauge

/-! A genuine two-sided evolution on a single full-measure set for every Gibbs density. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

theorem mesh_rebase (hd : dimensions d) (a : Lift l) (t r u : ℝ) :
    mesh (geometry l) (rotate t a).1 r u =
      mesh (geometry l) a.1 (t+r) (t+u) := by
  have p := (rotate t a).2.spacing hd
  have q := a.2.spacing hd
  unfold mesh
  have e {r u : ℝ} (h : r ≤ u) :
      route (wiring (geometry l)) (phase d (rotate t a).1) r u =
        route (wiring (geometry l)) (phase d a.1) (t+r) (t+u) := by
    refine byIntervals (fun r u =>
      route (wiring (geometry l)) (phase d (rotate t a).1) r u =
        route (wiring (geometry l)) (phase d a.1) (t+r) (t+u)) ?_ ?_ h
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
    have b := congrArg (route (wiring (geometry l)) (phase d a.1) (t+r) (t+u)) k
    rw [q.via,q.route_self] at b
    exact b

theorem advance_add (hd : dimensions d) (x : Box l) (t u : ℝ) :
    advance u (advance t x) = advance (t+u) x := by
  simp only [advance,rename,rotate_via,path,mesh_rebase hd,add_zero]
  exact congrArg (fun y => (rename (t+u) x.1,y)) (path_via hd x.1 x.2 0 t (t+u))

theorem advance_zero (hd : dimensions d) (h : x.1.1.1 0 ∈ Set.Ioo (0:ℝ) 2) :
    advance 0 x = x := by
  rw [advance,path_self hd,rename,rotate_start h]

theorem root_ae (l : Size d) (ht : 0 < T) :
    ∀ᵐ x ∂equilibrium T l, x.1.1.1 0 ∈ Set.Ioo (0:ℝ) 2 := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  exact Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (PL.root_range l))

theorem full_flow (hd : dimensions d) (ht : 0 < T) (l : Size d) (W : Box l → ENNReal) :
    ∀ᵐ x ∂(equilibrium T l).withDensity W, advance 0 x = x ∧
      ∀ t, safe (advance t x).2 ∧
      Complete (geometry l) (advance t x).1.1.1 (advance t x).2 ∧
      ∀ u, advance u (advance t x) = advance (t+u) x := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [box_safe ht l,root_ae l ht] with x h k
  refine ⟨advance_zero hd k,fun t => ?_⟩
  have m := path_safe hd x.1 0 t h
  exact ⟨m,complete hd (advance t x).1.1.2 m,advance_add hd x t⟩

end PureHeat.Charges
