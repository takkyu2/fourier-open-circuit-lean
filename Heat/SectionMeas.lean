module

public import Heat.Open

/-! Joint measurability in the angular environment: discrete choices and the moving windows. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Env

open Clock Circuit Band Classical
variable {Ω I Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

theorem select [Countable I] (k : Ω → I) (hk : ∀ i, MeasurableSet {z | k z = i})
    {f : I → Ω → Y} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun z => f (k z) z) := by
  intro U hU
  have e : (fun z => f (k z) z) ⁻¹' U = ⋃ i, {z | k z = i} ∩ (f i) ⁻¹' U := by
    ext z; simp
  rw [e]
  exact MeasurableSet.iUnion fun i => (hk i).inter (hf i hU)

theorem same_set [Countable I] {k : Ω → Set I}
    (hk : ∀ i, MeasurableSet {z | i ∈ k z}) (s : Set I) : MeasurableSet {z | k z = s} := by
  have e : {z | k z = s} = ⋂ i, {z | i ∈ k z ↔ i ∈ s} := by
    ext; simp [Set.ext_iff]
  rw [e]
  apply MeasurableSet.iInter; intro i
  by_cases h : i ∈ s
  · simpa only [h,iff_true] using hk i
  · simp only [h,iff_false]; exact (hk i).compl

variable {X E : Type*} [Fintype E] {A : Ω → E → ℝ} {Z : Ω → Config X E} {w : Wiring X E}

omit [Fintype E] in
theorem hit_meas (hA : ∀ e, Measurable fun z => A z e) (t u : ℝ) (e : E) :
    MeasurableSet {z | e ∈ hit (A z) t u} := by
  change MeasurableSet {z | ∃ m : ℤ, A z e + m ∈ Set.Ioc t (t+u)}
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun m : ℤ => ((hA e).add_const (m:ℝ)) measurableSet_Ioc

theorem update_meas (w : Wiring X E) (hA : ∀ e, Measurable fun z => A z e)
    (hZ : Measurable Z) (t u : ℝ) {F : Gate.State → Gate.State} (hF : Measurable F) :
    Measurable fun z => w.update (hit (A z) t u) F (Z z) :=
  select (fun z => hit (A z) t u) (same_set (hit_meas hA t u))
    (f := fun S z => w.update S F (Z z)) fun S => (w.measurable_update S hF).comp hZ

theorem section_meas (hA : ∀ e, Measurable fun z => A z e) (hs : ∀ z, Spaced w (A z))
    (t u : ℝ) (hZ : Measurable Z) : Measurable fun z => sectionAt w (A z) t u (Z z) := by
  refine Clock.generate (fun u => ∀ (t : ℝ) (Z : Ω → Config X E), Measurable Z →
    Measurable (fun z => sectionAt w (A z) t u (Z z))) ?_ ?_ ?_ u t Z hZ
  · intro v hv t Z hZ
    simp only [sectionAt,fun z => (hs z).small hv,next]
    exact update_meas w hA hZ _ _ Gate.measurable_scatter
  · intro t Z hZ
    simp only [sectionAt,fun z => (hs z).minus ⟨step_pos.le,le_rfl⟩,prev]
    exact update_meas w hA hZ _ _ Gate.equiv.measurable_invFun
  · intro u v p q t Z hZ
    simp only [fun z => (hs z).sections t u v]
    exact q _ _ (p _ _ hZ)

omit [Fintype E] in
theorem tone_meas (hA : ∀ e, Measurable fun z => A z e) {F : ℝ → ℝ} (hF : Measurable F)
    (t : ℝ) (e : E) : Measurable fun z => tone (A z) F t e := by
  let k := fun z => (⌊t-eps-A z e⌋,⌊t+eps-A z e⌋)
  have m : Measurable k := by unfold k; fun_prop
  apply select k (fun p => m (measurableSet_singleton p))
    (f := fun p z => ∑ j ∈ Finset.Ioc p.1 p.2, F (t - (A z e + j)))
  intro p
  exact Finset.measurable_fun_sum _ fun _ _ => hF.comp (by fun_prop)

theorem train_meas (hA : ∀ e, Measurable fun z => A z e) (hs : ∀ z, Spaced w (A z))
    (hZ : Measurable Z) {F : ℝ → ℝ} (hF : Measurable F) (t : ℝ) (e : E) :
    Measurable fun z => train w (A z) F e t t (Z z) := by
  simp only [fun z => Band.sample (hs z) F t e,route]
  exact (tone_meas hA hF _ _).mul ((measurable_transfer w e).comp
    (section_meas hA hs _ _ hZ))

end PureHeat.Env
