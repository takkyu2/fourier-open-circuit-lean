module

public import Heat.Packet

/-! Realizing the scalar equations by expectations on the actual circuit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit
variable {X E Ω : Type*} {d : ℕ} [Fintype E] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Wiring X E} {a : E → ℝ} {s : Ω → Config X E} {r : Ω → ℝ}
    {t u : ℝ}

def moves (w : Wiring X E) (a : E → ℝ) (t : ℝ) (s : Ω → Config X E) (e : E)
    (m : ℤ) (z : Ω) := delta (input w a t e m (s z))

def trial (w : Wiring X E) (a : E → ℝ) (t u : ℝ) (s : Ω → Config X E) (e : E)
    (z : Ω) := onWire w a (fun _ => delta) t u e (s z)

theorem moves_lp (hs : Spaced w a) (h : Stage μ s r) (e : E) (m : ℤ)
    (ht : t < a e+m) : MemLp (moves w a t s e m) 2 μ := by
  let v := max t (a e+m-step)
  have hv : t ≤ v := le_max_left _ _
  have hu : v < a e+m := max_lt ht (sub_lt_self _ step_pos)
  have hl : a e+m ≤ v+step := by linarith [show a e+m-step ≤ v from le_max_right _ _]
  have eq : moves w a t s e m = (fun z => transfer w e (route w a t v (s z))) := by
    ext z;rw [moves,← hs.input_via t v,hs.read hu hl]; rfl
  rw [eq];exact (h.run hs hv).lp_transfer w e

theorem trial_lp (hs : Spaced w a) (h : Stage μ s r) (e : E) (t u : ℝ) :
    MemLp (trial w a t u s e) 2 μ :=
  memLp_finsetSum _ fun m hm => moves_lp hs h e m ((mem_returns m).mp hm).1

theorem trial_mean (hs : Spaced w a) (h : Stage μ s r) (e : E) (t u : ℝ) :
    avg μ (trial w a t u s e) =
      along a e (fun m => cov μ (fun _ => 1) (moves w a t s e m)) t u := by
  unfold along
  change (∫ z, ∑ m ∈ returns a e t u, moves w a t s e m z ∂μ) = _
  rw [integral_finsetSum (returns a e t u) (fun m hm => int_of_lp (moves_lp hs h e m ((mem_returns m).mp hm).1))]
  simp [cov,moves]

variable [Fintype X] {p : Sites d → X} {b : Moves X d} {c : X → ℝ}
  {s₀ : Ω → PhaseSpace X d}

def measuredTrace (μ : Measure Ω) (b : Moves X d) (c : X → ℝ) (t : ℝ)
    (s : Ω → PhaseSpace X d) :=
  trace μ (wiring b) (phase d c) t s (fun _ => 1)

theorem reports (hd : dimensions d) (ha : short b c) (hp : Cover b p)
    (h : Stage μ s₀ r) (t : ℝ) (x : Sites d) (j : Fin d) :
    Reports (lifted p (measuredTrace μ b c t s₀)) (c ∘ p) t x j
      (fun m => cov μ (fun _ => 1) (moves (wiring b) (phase d c) t s₀ (p x,j,true) m)) := by
  intro m u ht hu hv
  have g := trace_transfer (ha.spacing hd) (h.reset 1) (e:=(p x,j,true)) m ht hu hv
  unfold lifted
  simp only [hp j x]
  exact g


omit [IsProbabilityMeasure μ] [Fintype X] in
theorem trace_mean (μ : Measure Ω) (b : Moves X d) (c : X → ℝ) (t u : ℝ)
    (s : Ω → PhaseSpace X d) :
    measuredTrace μ b c t s u = mean μ (fun z => mesh b c t u (s z)) :=
  (mean_eq _ _).symm

theorem trace_bound {M C D : ℝ} (hd : dimensions d) (ha : short b c) (p : Sites d → X)
    (h : Estimate μ s₀ r M C D) (t : ℝ) :
    Bounded (lifted p (measuredTrace μ b c t s₀)) t M := by
  intro u hu i
  unfold lifted
  rw [trace_mean]
  exact (h.advance (ha.spacing hd) hu).bounded _

theorem begun {T : Temperature d} {H D τ R : ℝ} (hd : dimensions d) (ha : short b c)
    (hp : Cover b p) (h : Stage μ s₀ r)
    (h₀ : ∀ x, Boxed (reach D τ R) x → ∀ b, |mean μ s₀ (b,p x) - sampled T R x| ≤ H/R)
    (t : ℝ) : Started T H D τ R (c ∘ p) t (lifted p (measuredTrace μ b c t s₀)) := by
  refine ⟨hp.short ha,hp.motion ((h.reset 1).evolves (ha.spacing hd) t),?_⟩
  intro i hi
  unfold lifted measuredTrace
  rw [trace_initial μ (ha.spacing hd),← mean_eq]
  exact h₀ _ hi _

end PureHeat.Lattice
