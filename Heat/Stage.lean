module

public import Heat.Coefficients

/-! Propagation of a general linear response. The scalar record may include earlier observations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Stats

open Circuit Classical
variable {X E Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → Config X E}
  {r : Ω → ℝ} {M C D : ℝ}

structure Stage (μ : Measure Ω) (s : Ω → Config X E) (r : Ω → ℝ) : Prop where
  past : Past μ s r
  lpRec : MemLp r 2 μ
  lp : ∀ i, MemLp (fun z => value i (s z)) 2 μ

def readout (μ : Measure Ω) (s : Ω → Config X E) (r : Ω → ℝ) (i : Port X) :=
  cov μ r (fun z => value i (s z))

def mean (μ : Measure Ω) (s : Ω → Config X E) (i : Port X) :=
  avg μ (fun z => value i (s z))

theorem mean_eq (μ : Measure Ω) (s : Ω → Config X E) :
    mean μ s = readout μ s (fun _ => 1) := by
  ext; simp [mean,avg,readout,cov]

variable (w : Wiring X E) (e : E)

theorem Stage.outputs (h : Stage μ s r) (i : Port X) :
    MemLp (fun z => value i (pulse w e (s z))) 2 μ := by
  have m : Measurable (fun z => value i (pulse w e (s z))) :=
    (value_meas i).comp ((measurable_pulse w e).comp h.past.meas)
  by_cases q : i = A w e ∨ i = B w e
  · have l : MemLp (fun z => value (A w e) (s z) + value (B w e) (s z)) 2 μ :=
      (h.lp _).add (h.lp _)
    refine l.mono m.aestronglyMeasurable ?_
    filter_upwards [h.past.safe] with z hz
    have p : 0 < value i (pulse w e (s z)) := by
      have a := (hz.forward (w.singleton e)).1 i.2 i.2
      unfold value pick
      split
      · exact a.2.1
      · exact a.1
    have f := ((hz.forward (w.singleton e)).1 (w.src e) (w.dst e))
    have f₁ : 0 < value (A w e) (pulse w e (s z)) := f.1
    have f₂ : 0 < value (B w e) (pulse w e (s z)) := f.2.1
    obtain ⟨a,b,_⟩ := redistrib w e (s z)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p]
    apply le_trans _ (le_abs_self _)
    rcases q with rfl|rfl <;> linarith
  · have k := not_or.mp q
    simp only [pulse_off w e _ k.1 k.2]
    exact h.lp i

theorem Stage.lp_noise (h : Stage μ s r) :
    MemLp (fun z => noise w e (s z)) 2 μ := by
  have e' : (fun z => noise w e (s z)) =
      (fun z => value (A w e) (pulse w e (s z)) -
      (1/2:ℝ) * (value (A w e) (s z) + value (B w e) (s z))) := by
    ext z; rw [(redistrib w e (s z)).1]; ring
  rw [e']
  exact (h.outputs w e _).sub (((h.lp _).add (h.lp _)).const_mul _)

theorem Stage.lp_transfer (h : Stage μ s r) :
    MemLp (fun z => transfer w e (s z)) 2 μ := by
  have eq (z) : transfer w e (s z) =
      value (A w e) (s z) - value (A w e) (pulse w e (s z)) := by
    rw [(pulse_fields w e _).1]; rfl
  simp only [eq]
  exact (h.lp _).sub (h.outputs w e _)

variable [IsProbabilityMeasure μ]

theorem Stage.pass (h : Stage μ s r) : Stage μ (fun z => pulse w e (s z)) r :=
  ⟨h.past.advance w e (f := fun x => x.1.2) measurable_fst.snd,h.lpRec,h.outputs w e⟩

theorem Stage.tally (h : Stage μ s r) (l : ℝ) :
    Stage μ (fun z => pulse w e (s z)) (fun z => r z + l*transfer w e (s z)) :=
  ⟨h.past.advance w e (f := fun x => x.1.2 + l*(x.1.1.1 (w.src e) - x.2.1)) (by fun_prop),
    h.lpRec.add ((h.lp_transfer w e).const_mul _),h.outputs w e⟩

theorem Stage.reset (h : Stage μ s r) (v : ℝ) : Stage μ s (fun _ => v) :=
  ⟨h.past.record (f := fun _ => v) measurable_const,memLp_const _,h.lp⟩

theorem Stage.noise_orth (h : Stage μ s r) :
    cov μ r (fun z => noise w e (s z)) = 0 :=
  h.past.orth w e Prod.snd measurable_snd (h.lpRec.integrable_mul (h.lp_noise w e))

theorem Stage.mean_transfer (h : Stage μ s r) :
    readout μ s r (A w e) - cov μ r (fun z => transfer w e (s z)) =
      (1/2:ℝ)*(readout μ s r (A w e) + readout μ s r (B w e)) := by
  unfold readout
  simp only [fun z => (redistrib w e (s z)).2.2]
  have p : MemLp (fun z => value (A w e) (s z) - value (B w e) (s z)) 2 μ :=
    (h.lp _).sub (h.lp _)
  rw [cov_sub_right h.lpRec (p.const_mul _) (h.lp_noise w e),h.noise_orth w e,
    cov_mul_right,cov_sub_right h.lpRec (h.lp _) (h.lp _)]
  ring

theorem Stage.average (h : Stage μ s r) :
    let y := fun z => pulse w e (s z)
    let m := (1/2:ℝ)*(readout μ s r (A w e) + readout μ s r (B w e))
    readout μ y r (A w e) = m ∧ readout μ y r (B w e) = m := by
  dsimp only
  unfold readout
  simp only [fun z => (redistrib w e (s z)).1,fun z => (redistrib w e (s z)).2.1]
  have p : MemLp (fun z => value (A w e) (s z) + value (B w e) (s z)) 2 μ :=
    (h.lp _).add (h.lp _)
  rw [cov_add_right h.lpRec (p.const_mul _) (h.lp_noise w e),
    cov_sub_right h.lpRec (p.const_mul _) (h.lp_noise w e),h.noise_orth w e,
    cov_mul_right,cov_add_right h.lpRec (h.lp _) (h.lp _)]
  simp

end PureHeat.Stats
