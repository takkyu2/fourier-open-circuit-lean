module

public import Heat.Fresh

/-! Recording the past without refreshing any internal coordinate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Circuit

open Gate Product Classical

variable {X E A B Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure Ω} {s : Ω → Config X E} {r : Ω → A}

/-- A cut of the circuit, together with a record of earlier observations. -/
structure Past (μ : Measure Ω) (s : Ω → Config X E) (r : Ω → A) : Prop where
  meas : Measurable s
  meas_rec : Measurable r
  safe : ∀ᵐ z ∂μ, PureHeat.safe (s z)
  fresh : Fresh μ (fun z => ((s z).1,r z)) (fun z => (s z).2.1)

theorem start_section [Countable X] [Countable E] {T : X → ℝ} (ht : ∀ i, 0 < T i)
    {f : Field X → A} (hf : Measurable f) :
    Past (sectionLaw E T) id (fun z => f z.1) := by
  have := prob_section E ht
  have h := prob_momenta ht
  refine ⟨measurable_id,hf.comp measurable_fst,ae_safe ht,?_⟩
  have hi : Fresh (sectionLaw E T) Prod.fst (fun z => z.2.1) := by
    unfold Fresh sectionLaw
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    have he : MeasurePreserving Prod.fst ((stream E).prod (stream E)) (stream E) :=
      ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
    exact (MeasurePreserving.id _).prod he
  exact hi.map (f := fun p => (p,f p)) (measurable_id.prodMk hf)

theorem Past.reweight [IsProbabilityMeasure μ] (h : Past μ s r) {f : Field X × A → ENNReal}
    (hf : Measurable f) :
    Past (μ.withDensity (fun z => f ((s z).1,r z))) s r :=
  ⟨h.meas,h.meas_rec,(withDensity_absolutelyContinuous _ _).ae_le h.safe,h.fresh.reweight f hf⟩

variable (w : Wiring X E) (e : E)

def pair (p : Field X) : Pair := (p.1 (w.src e), p.2 (w.dst e))
def pulse (z : Config X E) := w.update {e} scatter z
def output (z : Config X E) : Pair := (scatter (w.get z e)).1
def noise (z : Config X E) : ℝ := (output w e z).1 -
  ((pair w e z.1).1 + (pair w e z.1).2)/2
def transfer (z : Config X E) : ℝ := (pair w e z.1).1 - (output w e z).1

@[fun_prop] theorem measurable_pair : Measurable (pair w e) := by unfold pair; fun_prop
@[fun_prop] theorem measurable_pulse : Measurable (pulse w e) := w.measurable_update _ measurable_scatter
@[fun_prop] theorem measurable_output : Measurable (output w e) :=
  (measurable_scatter.comp (w.measurable_get e)).fst
@[fun_prop] theorem measurable_noise : Measurable (noise w e) := by unfold noise; fun_prop
@[fun_prop] theorem measurable_transfer : Measurable (transfer w e) := by unfold transfer; fun_prop

theorem pulse_mom (z : Config X E) :
    (pulse w e z).1 = install (w.src e) (w.dst e) z.1 (output w e z) := by
  rw [pulse,single_apply]; rfl

theorem pulse_read {z : Config X E} (hz : safe z) :
    (output w e z,(pulse w e z).2.1) = read e (pair w e z.1) z.2.1 := by
  have h := hz.edge w e
  have e₁ := roll_actual h.1 h.2.1 h.2.2.2.1 h.2.2.1
  change ((scatter (w.get z e)).1,(scatter (w.get z e)).2.1) =
    roll (pair w e z.1) (z.2.1 e) at e₁
  rw [pulse, single_apply, read,← e₁]
  rfl

variable [IsProbabilityMeasure μ]

theorem Past.record (h : Past μ s r) {f : Field X × A → B} (hf : Measurable f) :
    Past μ s (fun z => f ((s z).1,r z)) :=
  ⟨h.meas,hf.comp (h.meas.fst.prodMk h.meas_rec),h.safe,
    h.fresh.map (f := fun x => (x.1,f x)) (measurable_fst.prodMk hf)⟩

theorem Past.extend (h : Past μ s r) :
    Fresh μ (fun z => (((s z).1,r z),output w e (s z))) (fun z => (pulse w e (s z)).2.1) := by
  have p : ∀ᵐ z ∂μ, fuel (pair w e (s z).1) :=
    h.safe.mono fun z hz => (hz.edge w e).1
  have a := h.fresh.extend e (fun x => pair w e x.1) ((measurable_pair w e).comp measurable_fst) p
  refine a.congr ((h.meas.fst.prodMk h.meas_rec).prodMk ((measurable_output w e).comp h.meas))
    ((measurable_pulse w e).comp h.meas).snd.fst ?_ ?_
  · filter_upwards [h.safe] with z hz
    rw [← pulse_read w e hz]
  · filter_upwards [h.safe] with z hz
    rw [← pulse_read w e hz]

theorem Past.advance (h : Past μ s r) {f : (Field X × A) × Pair → B} (hf : Measurable f) :
    Past μ (fun z => pulse w e (s z)) (fun z => f (((s z).1,r z),output w e (s z))) := by
  refine ⟨(measurable_pulse w e).comp h.meas,
    hf.comp ((h.meas.fst.prodMk h.meas_rec).prodMk ((measurable_output w e).comp h.meas)),
    h.safe.mono (fun z hz => hz.forward (w.singleton e)),?_⟩
  simp only [pulse_mom]
  apply (h.extend w e).map (f := fun x => (install (w.src e) (w.dst e) x.1.1 x.2,f x))
  unfold install
  exact (Measurable.prodMk
    (measurable_update'.comp (measurable_fst.fst.fst.prodMk measurable_snd.fst))
    (measurable_update'.comp (measurable_fst.fst.snd.prodMk measurable_snd.snd))).prodMk hf

theorem Past.integrate (h : Past μ s r) (f : (Field X × A) × Pair → ℝ) (hf : Measurable f)
    (hi : Integrable (fun z => f (((s z).1,r z),output w e (s z))) μ) :
    (∫ z, f (((s z).1,r z),output w e (s z)) ∂μ) =
    ∫ z, ∫ q, f (((s z).1,r z),q) ∂kernel (pair w e (s z).1) ∂μ := by
  let g := fun x : (Field X × A) × ℝ => f (x.1,(roll (pair w e x.1.1) x.2).1)
  have mg : Measurable g := by
    apply hf.comp (g := f) (f := fun x : (Field X × A) × ℝ => (x.1,(roll (pair w e x.1.1) x.2).1))
    unfold roll; fun_prop
  have eq : (fun z => f (((s z).1,r z),output w e (s z))) =ᵐ[μ]
      (fun z => g (((s z).1,r z),(s z).2.1 e)) := by
    filter_upwards [h.safe] with z hz
    have a := congrArg Prod.fst (pulse_read w e hz)
    exact congrArg (fun q => f (((s z).1,r z),q)) a
  rw [integral_congr_ae eq,h.fresh.integrate e g mg (hi.congr eq)]
  apply integral_congr_ae
  filter_upwards [h.safe] with z hz
  have mp := draw_law (p := pair w e (s z).1) (hz.edge w e).1
  rw [← mp.map_eq,integral_map (f := fun q => f (((s z).1,r z),q)) mp.measurable.aemeasurable
    (hf.comp measurable_prodMk_left).aestronglyMeasurable]

theorem Past.orth (h : Past μ s r) (g : Field X × A → ℝ) (hg : Measurable g)
    (hi : Integrable (fun z => g ((s z).1,r z) * noise w e (s z)) μ) :
    (∫ z, g ((s z).1,r z) * noise w e (s z) ∂μ) = 0 := by
  let f := fun x : (Field X × A) × Pair => g x.1 *
    (x.2.1 - ((pair w e x.1.1).1 + (pair w e x.1.1).2)/2)
  refine (h.integrate w e f (by unfold f; fun_prop) hi).trans ?_
  have eq : (fun z => ∫ q, f (((s z).1,r z),q) ∂kernel (pair w e (s z).1)) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [h.safe] with z hz
    have hp : fuel (pair w e (s z).1) := (hz.edge w e).1
    have := kernel_prob hp
    have h1 : Integrable (fun q => q.1) (kernel (pair w e (s z).1)) := by
      simpa using kernel_int hp 1
    dsimp only [f]
    rw [integral_const_mul,integral_sub h1 (integrable_const _),kernel_mean hp,integral_const]
    simp
  rw [integral_congr_ae eq, integral_zero]

theorem Past.noise_zero (h : Past μ s r) (hi : Integrable (fun z => noise w e (s z)) μ) :
    (∫ z, noise w e (s z) ∂μ) = 0 := by
  simpa using h.orth w e (fun _ => 1) measurable_const (by simpa using hi)

theorem Past.noise_square (h : Past μ s r)
    (hi : Integrable (fun z => noise w e (s z)^2) μ) :
    (∫ z, noise w e (s z)^2 ∂μ) =
    ∫ z, ((pair w e (s z).1).1 + (pair w e (s z).1).2)^2 / 12 ∂μ := by
  let f := fun x : (Field X × A) × Pair =>
    (x.2.1 - ((pair w e x.1.1).1 + (pair w e x.1.1).2)/2)^2
  refine (h.integrate w e f (by unfold f; fun_prop) hi).trans ?_
  apply integral_congr_ae
  filter_upwards [h.safe] with z hz
  let p := pair w e (s z).1
  have hp : fuel p := (hz.edge w e).1
  have := kernel_prob hp
  have h1 : Integrable (fun q => q.1) (kernel p) := by simpa using kernel_int hp 1
  change (∫ q, (q.1 - (p.1+p.2)/2)^2 ∂kernel p) = (p.1+p.2)^2 / 12
  have hi' := h1.const_mul (p.1+p.2)
  have eq (q : Pair) : (q.1 - (p.1+p.2)/2)^2 =
      q.1^2 - (p.1+p.2)*q.1 + ((p.1+p.2)/2)^2 := by ring
  simp_rw [eq]
  rw [integral_add (f := fun q : Pair => q.1^2 - (p.1+p.2)*q.1) ((kernel_int hp 2).sub hi') (integrable_const _),
    integral_sub (kernel_int hp 2) hi', integral_const_mul,kernel_mean hp,kernel_square hp,integral_const]
  simp
  ring

end PureHeat.Circuit
