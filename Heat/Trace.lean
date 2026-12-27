module

public import Heat.Propagation

/-! The conditional means and every earlier covariance obey the same asynchronous averaging rule. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Stats

open Clock Circuit Classical

variable {X E Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : Ω → Config X E} {r : Ω → ℝ} {w : Wiring X E} {a : E → ℝ} {t u v : ℝ} {e : E}

theorem Stage.edge (h : Stage μ s r) {S : Finset E} (hm : w.Matching S) (he : e ∈ S) :
    let y := fun z => w.update S Gate.scatter (s z)
    let m := (1/2:ℝ)*(readout μ s r (A w e) + readout μ s r (B w e))
    readout μ y r (A w e) = m ∧ readout μ y r (B w e) = m := by
  have eq (z) := (hm.get_update (s z) Gate.scatter he).trans
    (((w.singleton e).get_update (s z) Gate.scatter (Set.mem_singleton e)).symm)
  have a (z) : value (A w e) (w.update S Gate.scatter (s z)) =
      value (A w e) (pulse w e (s z)) := congrArg (fun q => q.1.1) (eq z)
  have b (z) : value (B w e) (w.update S Gate.scatter (s z)) =
      value (B w e) (pulse w e (s z)) := congrArg (fun q => q.1.2) (eq z)
  dsimp only
  unfold readout
  simp only [a,b]
  exact h.average w e

def node (w : Wiring X E) (e : E) (side : Bool) := if side then B w e else A w e

def idle (w : Wiring X E) (S : Set E) (i : Port X) :=
  ∀ e ∈ S, ∀ side, node w e side ≠ i

theorem idle_value {S : Set E} {i : Port X} (h : idle w S i) (z : Config X E) :
    value i (w.update S Gate.scatter z) = value i z := by
  rcases i with ⟨p,i⟩
  cases p
  · exact Wiring.off_src z Gate.scatter (show ¬Wiring.onPort w.src S i from
      fun ⟨e,he,eq⟩ => h e he false (Prod.ext rfl eq))
  · exact Wiring.off_dst z Gate.scatter (show ¬Wiring.onPort w.dst S i from
      fun ⟨e,he,eq⟩ => h e he true (Prod.ext rfl eq))

def average (w : Wiring X E) (e : E) (f : Coeff X) := (1/2:ℝ) * (f (A w e) + f (B w e))

def Evolves (w : Wiring X E) (a : E → ℝ) (t : ℝ) (q : ℝ → Coeff X) : Prop :=
  ∀ u v, t ≤ u → u ≤ v → v ≤ u+step →
    (∀ e ∈ active a u v, ∀ p, q v (node w e p) = average w e (q u)) ∧
    (∀ i, idle w (active a u v) i → q v i = q u i)

theorem Evolves.off {q : ℝ → Coeff X} (h : Evolves w a t q) (ht : t ≤ u) (hu : u ≤ v)
    (i : Port X) (hi : idle w (active a u v) i) : q v i = q u i := by
  suffices t ≤ u → idle w (active a u v) i → q v i = q u i from this ht hi
  refine byIntervals (fun p r => t ≤ p → idle w (active a p r) i → q r i = q p i) ?_ ?_ hu
  · intro p r hp hr h₀ hx; exact (h p r h₀ hp hr).2 i hx
  · intro p k r hp hk a₁ a₂ h₀ hx
    exact (a₂ (h₀.trans hp) fun e ⟨m,g,f⟩ => hx e ⟨m,hp.trans_lt g,f⟩).trans
      (a₁ h₀ fun e ⟨m,g,f⟩ => hx e ⟨m,g,f.trans hk⟩)

theorem Evolves.bounds {q : ℝ → Coeff X} (h : Evolves w a t q)
    (ht : t ≤ u) (hu : u ≤ v) {lo hi : ℝ} (g : ∀ i, q u i ∈ Set.Icc lo hi) :
    ∀ i, q v i ∈ Set.Icc lo hi := by
  suffices t ≤ u → (∀ i, q u i ∈ Set.Icc lo hi) → ∀ i, q v i ∈ Set.Icc lo hi from this ht g
  refine byIntervals (fun u v => t ≤ u → (∀ i, q u i ∈ Set.Icc lo hi) →
    ∀ i, q v i ∈ Set.Icc lo hi) ?_ ?_ hu
  · intro u v p k h₀ f i
    by_cases x : idle w (active a u v) i
    · rw [(h _ _ h₀ p k).2 i x]; exact f _
    · unfold idle at x; push Not at x
      obtain ⟨e,he,b,rfl⟩ := x
      rw [(h _ _ h₀ p k).1 e he,average]
      constructor <;> linarith [(f (A w e)).1,(f (A w e)).2,(f (B w e)).1,(f (B w e)).2]
  · exact fun _ _ _ h₁ _ p k h₀ f => k (h₀.trans h₁) (p h₀ f)

variable [Fintype E]

def trace (μ : Measure Ω) (w : Wiring X E) (a : E → ℝ) (t : ℝ) (s : Ω → Config X E)
    (r : Ω → ℝ) (v : ℝ) := readout μ (fun z => route w a t v (s z)) r

omit [IsProbabilityMeasure μ] [Fintype E] in
theorem trace_initial (μ : Measure Ω) (hs : Spaced w a) (t : ℝ) (s : Ω → Config X E) (r) :
    trace μ w a t s r t = readout μ s r := by
  simp only [trace,hs.route_self]

theorem Stage.evolves (h : Stage μ s r) (hs : Spaced w a) (t : ℝ) :
    Evolves w a t (trace μ w a t s r) := by
  intro u v ht hu hv
  have k := h.run hs ht
  have hm : w.Matching (events a u v) := by rw [events_set];exact hs.active_matching hv
  constructor
  · intro e he p
    have f := k.edge hm (mem_events.mpr he)
    rw [events_set,← hs.run hu hv] at f
    simp only [hs.via] at f
    cases p
    · exact f.1
    · exact f.2
  · intro i hi
    unfold trace readout
    simp only [← hs.via t u v,hs.run hu hv,idle_value hi]


theorem trace_transfer (hs : Spaced w a) (h : Stage μ s r) (m : ℤ)
    (ht : t ≤ u) (hu : u < a e + m) (hv : a e + m ≤ u + step) :
    cov μ r (fun z => delta (input w a t e m (s z))) =
      (trace μ w a t s r u (A w e) - trace μ w a t s r u (B w e)) / 2 := by
  have f := (h.run hs ht).mean_transfer w e
  have eq (z) : delta (input w a t e m (s z)) = transfer w e (route w a t u (s z)) := by
    rw [← hs.input_via t u,hs.read hu hv]; rfl
  simp only [eq,trace]
  linarith

end PureHeat.Stats
