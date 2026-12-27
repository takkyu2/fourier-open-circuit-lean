module

public import Heat.Innovations

/-! A discrete integration by parts over a matching and over arbitrary time intervals. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Circuit

open Clock Classical

variable {X E : Type*} {w : Wiring X E} {a : E → ℝ} {t u v : ℝ}

theorem byPorts [Fintype X] {p : E → X} {S : Finset E} (hm : Set.InjOn p (↑S))
    {g : X → ℝ} (h : ∀ i, ¬Wiring.onPort p S i → g i = 0) :
    ∑ i, g i = ∑ e ∈ S, g (p e) := by
  rw [← sum_image (f := g) hm]
  symm
  refine sum_subset (subset_univ _) fun i _ hi => h i ?_
  simpa only [Wiring.onPort,mem_coe,mem_image] using hi

variable [Fintype X]

def inc (T : ℝ) (l r l' r' : ℝ) (q : Gate.State) :=
  l' * ((Gate.scatter q).1.1 - T) - l * (q.1.1 - T) +
  (r' * ((Gate.scatter q).1.2 - T) - r * (q.1.2 - T))

theorem linear_step {S : Finset E} (hm : w.Matching S) (T : ℝ) (l r l' r' : X → ℝ)
    (hl : ∀ i, ¬Wiring.onPort w.src S i → l' i = l i)
    (hr : ∀ i, ¬Wiring.onPort w.dst S i → r' i = r i) (s : Config X E) :
    linear T l' r' (w.update S Gate.scatter s) - linear T l r s =
      ∑ e ∈ S, inc T (l (w.src e)) (r (w.dst e)) (l' (w.src e)) (r' (w.dst e)) (w.get s e) := by
  let z := w.update S Gate.scatter s
  let f := fun i => l' i * fluct T false i z - l i * fluct T false i s
  let g := fun i => r' i * fluct T true i z - r i * fluct T true i s
  have hf : ∑ i, f i = ∑ e ∈ S, f (w.src e) := by
    refine byPorts hm.1 fun i hi => ?_
    simp [f,z,hl _ hi,fluct,port,Wiring.off_src s Gate.scatter hi]
  have hg : ∑ i, g i = ∑ e ∈ S, g (w.dst e) := by
    refine byPorts hm.2 fun i hi => ?_
    simp [g,z,hr _ hi,fluct,port,Wiring.off_dst s Gate.scatter hi]
  have d : linear T l' r' z - linear T l r s = (∑ i, f i) + (∑ i, g i) := by
    simp only [linear,f,g,sum_sub_distrib]
    ring
  rw [d,hf,hg,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [inc,← hm.get_update s Gate.scatter he]
  rfl

/-- Energy carried from the A port to the B port, counted at the returns. -/
def impulse [Fintype E] (w : Wiring X E) (a x : E → ℝ) (t u : ℝ) :=
  Clock.total w a (fun e q => x e * delta q) t u

def corrector (T : ℝ) (l r : ℝ → X → ℝ) (t : ℝ) := linear (E := E) T (l t) (r t)

variable [Fintype E]

theorem telescope (hs : Spaced w a) (T : ℝ) (l r : ℝ → X → ℝ) (x y : E → ℝ)
    (hl : ∀ t u, t ≤ u → u ≤ t+step → ∀ i,
      ¬Wiring.onPort w.src (active a t u) i → l u i = l t i)
    (hr : ∀ t u, t ≤ u → u ≤ t+step → ∀ i,
      ¬Wiring.onPort w.dst (active a t u) i → r u i = r t i)
    (hc : ∀ t u, t ≤ u → u ≤ t+step → ∀ e ∈ active a t u, ∀ q,
      x e * delta q + inc T (l t (w.src e)) (r t (w.dst e)) (l u (w.src e)) (r u (w.dst e)) q
        = y e * xi q)
    (h : t ≤ u) (s : Config X E) :
    impulse w a x t u s +
    (corrector T l r u (route w a t u s) - corrector T l r t s) = innovations w a y t u s := by
  revert s
  refine byIntervals (fun t u => ∀ s, impulse w a x t u s +
    (corrector T l r u (route w a t u s) - corrector T l r t s) = innovations w a y t u s) ?_ ?_ h
  · intro t u h k s
    have hm : w.Matching ↑(events a t u) := by rw [events_set]; exact hs.active_matching k
    have e := linear_step hm T (l t) (r t) (l u) (r u)
      (by rw [events_set]; exact hl _ _ h k) (by rw [events_set]; exact hr _ _ h k) s
    rw [events_set,← hs.run h k] at e
    unfold impulse corrector innovations
    rw [hs.total_small _ k,hs.total_small _ k,e,← sum_add_distrib]
    exact sum_congr rfl fun f hf => hc t u h k f (mem_events.mp hf) _
  · intro t u v h k p q s
    unfold impulse innovations at *
    rw [hs.total_add _ h k,hs.total_add _ h k,← p s,← q,hs.via]
    ring

omit [Fintype E] in
theorem energy_formula (s : Config X E) :
    energy s = linear 0 (fun _ => 1) (fun _ => 1) s := by
  simp [energy,linear,fluct,port,sum_add_distrib]

theorem conservation (hs : Spaced w a) (t u : ℝ) (s : Config X E) :
    energy (route w a t u s) = energy s := by
  have eq {t u : ℝ} (h : t ≤ u) (z : Config X E) : energy (route w a t u z) = energy z := by
    have p := telescope hs 0 (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0) (fun _ => 0)
      (by intros; rfl) (by intros; rfl) (by
        intro t u h k e he q; simp only [inc,zero_mul,one_mul]; linarith [Gate.total q]) h z
    simp [corrector,impulse,innovations,total,onWire] at p
    rw [energy_formula,energy_formula]; exact sub_eq_zero.mp p
  rcases le_total t u with h|h
  · exact eq h s
  · have e := eq h (route w a t u s)
    rw [hs.via,hs.route_self] at e
    exact e.symm

theorem equilibrium_heat (E : Type*) (X : Type*) [Fintype X] {T : ℝ} (ht : 0 < T) :
    ms (eqLaw X E T) (fun s => energy s - 2*Fintype.card X*T) = 2*Fintype.card X*T^2 := by
  have e : (fun s : Config X E => energy s - 2*Fintype.card X*T) =
      linear T (fun _ => 1) (fun _ => 1) := by
    ext s
    simp [energy,linear,fluct,port,sum_add_distrib,sum_sub_distrib]
    ring
  rw [e, linear_ms ht]
  simp
  ring

end PureHeat.Circuit
