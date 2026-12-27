module

public import Heat.Stationary

/-! Disintegration after conditioning on the past of a deterministic circuit. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Circuit

open Gate Product Classical
open scoped ENNReal

variable {E : Type*}

def read (e : E) (p : Pair) (u : E → ℝ) : Pair × (E → ℝ) :=
  ((roll p (u e)).1,Function.update u e (roll p (u e)).2)

@[fun_prop] theorem measurable_read (e : E) : Measurable (fun x : Pair × (E → ℝ) => read e x.1 x.2) := by
  have m : Measurable (fun p : Pair × ℝ => roll p.1 p.2) := by unfold roll; fun_prop
  have h : Measurable (fun x : Pair × (E → ℝ) => roll x.1 (x.2 e)) :=
    m.comp (by fun_prop : Measurable (fun x : Pair × (E → ℝ) => (x.1,x.2 e)))
  exact h.fst.prodMk (measurable_update'.comp (measurable_snd.prodMk h.snd))

theorem read_law (e : E) {p : Pair} (hp : fuel p) :
    MeasurePreserving (read e p) (stream E) ((kernel p).prod (stream E)) := by
  have h := kernel_prob hp
  have a : MeasurePreserving (resample e) (coin.prod (stream E)) (stream E) :=
    resample_preserving (fun _ => coin) e
  have b := ((MeasurePreserving.id (kernel p)).prod a).comp
    ((measurePreserving_prodAssoc (kernel p) coin (stream E)).comp
      ((roll_law hp).prod (MeasurePreserving.id (stream E))))
  have m : Measurable (read e p) :=
    (measurable_read e).comp (measurable_const.prodMk measurable_id)
  refine ⟨m,?_⟩
  have he : read e p ∘ resample e = fun x : ℝ × (E → ℝ) =>
      ((roll p x.1).1,Function.update x.2 e (roll p x.1).2) := by
    ext <;> simp [read,resample]
  nth_rw 1 [← a.map_eq]
  rw [Measure.map_map m a.measurable, he]
  exact b.map_eq

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure Ω} {y : Ω → A} {u : Ω → E → ℝ}

/-- Past data and the unconsumed coordinates. No independence between the
past data themselves is imposed. -/
def Fresh (μ : Measure Ω) (y : Ω → A) (u : Ω → E → ℝ) : Prop :=
  MeasurePreserving (fun z => (y z,u z)) μ ((μ.map y).prod (stream E))

theorem Fresh.meas (h : Fresh μ y u) : Measurable y :=
  MeasurePreserving.measurable h |>.fst

theorem Fresh.stream_meas (h : Fresh μ y u) : Measurable u :=
  MeasurePreserving.measurable h |>.snd

theorem Fresh.map [IsProbabilityMeasure μ] (h : Fresh μ y u) {f : A → B} (hf : Measurable f) :
    Fresh μ (fun z => f (y z)) u := by
  have ha : MeasurePreserving f (μ.map y) (μ.map (f ∘ y)) :=
    ⟨hf,Measure.map_map hf h.meas⟩
  exact (ha.prod (MeasurePreserving.id (stream E))).comp h

theorem Fresh.congr {b : Ω → A} {v : Ω → E → ℝ} (h : Fresh μ y u)
    (hb : Measurable b) (hv : Measurable v) (eb : y =ᵐ[μ] b) (ev : u =ᵐ[μ] v) :
    Fresh μ b v := by
  refine ⟨hb.prodMk hv,?_⟩
  have e : (fun z => (y z,u z)) =ᵐ[μ] (fun z => (b z,v z)) := by
    filter_upwards [eb,ev] with z ey eu
    rw [ey,eu]
  rw [← Measure.map_congr e,← Measure.map_congr eb]
  exact (MeasurePreserving.map_eq h)

theorem map_pair {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {η : Measure A} [IsFiniteMeasure η] {ρ : Measure U} [IsProbabilityMeasure ρ]
    {σ : Measure V} [IsProbabilityMeasure σ] {f : A × U → B × V} (hf : Measurable f)
    (h : ∀ᵐ a ∂η, ∃ κ : Measure B, ρ.map (fun x => f (a,x)) = κ.prod σ) :
    (η.prod ρ).map f = ((η.prod ρ).map (fun x => (f x).1)).prod σ := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply hf (hs.prod ht),Measure.prod_prod,Measure.map_apply hf.fst hs,
    Measure.prod_apply (hf (hs.prod ht)),Measure.prod_apply (hf.fst hs),
    ← lintegral_mul_const _ (measurable_measure_prodMk_left (hf.fst hs))]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  obtain ⟨κ,hκ⟩ := ha
  have m : Measurable (fun x => f (a,x)) := hf.comp measurable_prodMk_left
  have l := congrArg (fun ν : Measure (B × V) => ν (s ×ˢ t)) hκ
  have r := congrArg (fun ν : Measure (B × V) => ν (s ×ˢ Set.univ)) hκ
  rw [Measure.map_apply m (hs.prod ht),Measure.prod_prod] at l
  rw [Measure.map_apply m (hs.prod MeasurableSet.univ),Measure.prod_prod,
    measure_univ,mul_one] at r
  have eq : (fun x => f (a,x)) ⁻¹' (s ×ˢ Set.univ) =
      Prod.mk a ⁻¹' ((fun x => (f x).1) ⁻¹' s) := by ext; simp
  rw [eq] at r
  rw [r]
  exact l

theorem Fresh.extend [IsProbabilityMeasure μ] (h : Fresh μ y u) (e : E) (p : A → Pair)
    (hm : Measurable p) (hp : ∀ᵐ z ∂μ, fuel (p (y z))) :
    Fresh μ (fun z => (y z,(read e (p (y z)) (u z)).1))
      (fun z => (read e (p (y z)) (u z)).2) := by
  let f := fun x : A × (E → ℝ) =>
    ((x.1,(read e (p x.1) x.2).1),(read e (p x.1) x.2).2)
  have m : Measurable f := by
    have mr := (measurable_read e).comp ((hm.comp measurable_fst).prodMk
      (measurable_snd (α := A)))
    exact (measurable_fst.prodMk mr.fst).prodMk mr.snd
  have H : ∀ᵐ a ∂μ.map y, fuel (p a) := by
    refine (ae_map_iff h.meas.aemeasurable ?_).2 hp
    simp only [fuel, Set.ofPred_and]
    exact (measurableSet_lt measurable_const hm.fst).inter
      ((measurableSet_lt measurable_const hm.snd).inter
        ((hm.fst meas_irr).inter ((hm.snd meas_irr).inter ((hm.fst.add hm.snd) meas_irr))))
  have b : ∀ᵐ a ∂μ.map y, ∃ κ : Measure (A × Pair),
      (stream E).map (fun x => f (a,x)) = κ.prod (stream E) := by
    filter_upwards [H] with a ha
    have := kernel_prob ha
    exact ⟨(kernel (p a)).map (Prod.mk a),
      (((show MeasurePreserving (Prod.mk a) (kernel (p a)) ((kernel (p a)).map (Prod.mk a)) from
        ⟨measurable_prodMk_left,rfl⟩).prod (MeasurePreserving.id (stream E))).comp (read_law e ha)).map_eq⟩
  have my : Measurable (fun z => (y z,u z)) := MeasurePreserving.measurable h
  refine ⟨m.comp my,?_⟩
  have he := map_pair m b
  rw [← MeasurePreserving.map_eq h,Measure.map_map m my,Measure.map_map m.fst my] at he
  exact he

theorem Fresh.eval [IsProbabilityMeasure μ] (h : Fresh μ y u) (e : E) :
    MeasurePreserving (fun z => (y z,u z e)) μ ((μ.map y).prod coin) :=
  ((MeasurePreserving.id (μ.map y)).prod (stream_eval e)).comp h

theorem Fresh.integrate [IsProbabilityMeasure μ] (h : Fresh μ y u) (e : E) (f : A × ℝ → ℝ)
    (hf : Measurable f) (hint : Integrable (fun z => f (y z,u z e)) μ) :
    (∫ z, f (y z,u z e) ∂μ) = ∫ z, ∫ r, f (y z,r) ∂coin ∂μ := by
  have m := h.eval e
  have fi := (m.integrable_comp hf.aestronglyMeasurable).mp hint
  rw [← integral_map m.measurable.aemeasurable hf.aestronglyMeasurable,
    m.map_eq,integral_prod f fi,integral_map h.meas.aemeasurable
      (hf.stronglyMeasurable.integral_prod_right' (ν := coin)).aestronglyMeasurable]

theorem Fresh.reweight [IsProbabilityMeasure μ] (h : Fresh μ y u)
    (g : A → ℝ≥0∞) (hg : Measurable g) :
    Fresh (μ.withDensity (g ∘ y)) y u := by
  have m : MeasurePreserving (fun z => (y z,u z)) μ ((μ.map y).prod (stream E)) := h
  have hy : (μ.withDensity (g ∘ y)).map y = (μ.map y).withDensity g := by
    ext s hs
    rw [Measure.map_apply h.meas hs,withDensity_apply _ (h.meas hs),
      withDensity_apply _ hs,← lintegral_indicator hs,
      lintegral_map (hg.indicator hs) h.meas,← lintegral_indicator (h.meas hs)]
    refine lintegral_congr fun z => ?_
    by_cases he : y z ∈ s <;> simp [he]
  refine ⟨m.measurable,?_⟩
  rw [hy,prod_withDensity_left hg]
  ext s hs
  rw [Measure.map_apply m.measurable hs,withDensity_apply _ (m.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator hs,
    ← m.lintegral_comp ((show Measurable (fun a : A × (E → ℝ) => g a.1) from hg.comp measurable_fst).indicator hs),← lintegral_indicator (m.measurable hs)]
  refine lintegral_congr fun z => ?_
  by_cases he : (y z,u z) ∈ s <;> simp [he]

end PureHeat.Circuit
