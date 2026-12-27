module

public import Heat.Products
public import Heat.Lattice

/-! Equilibrium propagation across arbitrary time sections on countable graphs. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Product

open Gate Classical Wiring

theorem preserve_limit {I A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [HasOuterApproxClosed A] {μ : Measure A} [IsFiniteMeasure μ]
    {l : Filter I} [l.IsCountablyGenerated] [l.NeBot] {f : A → A} (hf : Measurable f)
    {g : I → A → A} (hg : ∀ i, MeasurePreserving (g i) μ μ)
    (h : ∀ x, Tendsto (fun i => g i x) l (𝓝 (f x))) : MeasurePreserving f μ μ := by
  refine ⟨hf,ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_⟩
  rw [integral_map hf.aemeasurable φ.continuous.aestronglyMeasurable]
  have t : Tendsto (fun i => ∫ x, φ (g i x) ∂μ) l (𝓝 (∫ x, φ (f x) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖)
      (Eventually.of_forall fun i => (φ.continuous.measurable.comp (hg i).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun i => ae_of_all μ fun x => φ.norm_coe_le_norm _)
      (integrable_const _) ?_
    exact ae_of_all μ fun x => (φ.continuous.tendsto _).comp (h x)
  have e (i : I) : (∫ x, φ (g i x) ∂μ) = ∫ x, φ x ∂μ := by
    rw [← integral_map (hg i).measurable.aemeasurable φ.continuous.aestronglyMeasurable,(hg i).map_eq]
  simp_rw [e] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

variable {X E : Type*} {w : Wiring X E} {S : Set E}

def approx (S : Set E) (s : Finset E) := s.filter (· ∈ S)

theorem in_approx (S : Set E) (e : E) :
    ∀ᶠ s : Finset E in atTop, (e ∈ approx S s ↔ e ∈ S) := by
  filter_upwards [eventually_ge_atTop ({e} : Finset E)] with s hs
  have he : e ∈ s := hs (mem_singleton_self e)
  simp [approx,he]

theorem sub_approx (S : Set E) (s : Finset E) : (↑(approx S s) : Set E) ⊆ S :=
  fun _ h => (mem_filter.mp h).2

theorem write_lim {v : E → X} (hv : S.InjOn v) (f : E → ℝ) (p : X → ℝ) :
    Tendsto (fun s => write v (approx S s) f p) atTop (𝓝 (write v S f p)) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_nhds_of_eventually_eq
  by_cases h : onPort v S i
  · obtain ⟨e,he,rfl⟩ := h
    filter_upwards [in_approx S e] with s h
    rw [write_used (hv.mono (sub_approx S s)) _ _ (h.mpr he), write_used hv _ _ he]
  · refine Eventually.of_forall fun s => ?_
    have no : ¬onPort v (approx S s) i := fun ⟨e,he,h'⟩ => h ⟨e,sub_approx S s he,h'⟩
    rw [write_off no,write_off h]

theorem update_lim (hm : w.Matching S) (F : Gate.State → Gate.State) (z : Config X E) :
    Tendsto (fun s => w.update (approx S s) F z) atTop (𝓝 (w.update S F z)) := by
  unfold update
  refine Tendsto.prodMk_nhds ((write_lim hm.1 _ _).prodMk_nhds (write_lim hm.2 _ _))
    (Tendsto.prodMk_nhds ?_ ?_) <;> rw [tendsto_pi_nhds] <;> intro e <;>
    apply tendsto_nhds_of_eventually_eq <;>
    filter_upwards [in_approx S e] with s hs <;> simp [hs]

variable [Countable X] [Countable E] {T : ℝ}

theorem matching_preserving (ht : 0 < T) (hm : w.Matching S) {F : Gate.State → Gate.State}
    (hf : MeasurePreserving F (joint T) (joint T)) :
    MeasurePreserving (w.update S F) (sectionLaw E (fun _ : X => T)) (sectionLaw E (fun _ : X => T)) := by
  have := prob_section E (X := X) (T := fun _ => T) (fun _ => ht)
  exact preserve_limit (w.measurable_update S hf.measurable)
    (fun s => finite_preserving ht hf (approx S s) (hm.mono (sub_approx _ _))) (update_lim hm F)

open Clock

theorem time_preserving {a : E → ℝ} (ht : 0 < T) (ha : Spaced w a) (t u : ℝ) :
    MeasurePreserving (sectionAt w a t u)
      (sectionLaw E (fun _ => T)) (sectionLaw E (fun _ => T)) := by
  revert t
  refine generate (fun u => ∀ t, MeasurePreserving (sectionAt w a t u)
      (sectionLaw E (fun _ => T)) (sectionLaw E (fun _ => T))) ?_ ?_ ?_ u
  · intro v hv t
    unfold sectionAt
    simp only [ha.small hv,next]
    exact matching_preserving ht (ha.matching _ hv.2) (gibbs_preserving ht)
  · intro t
    unfold sectionAt
    simp only [ha.minus ⟨step_pos.le,le_rfl⟩,prev]
    exact matching_preserving ht (ha.matching _ le_rfl) (backward_gibbs ht)
  · intro u v hu hv t
    rw [show sectionAt w a t (u+v) = sectionAt w a (t+u) v ∘ sectionAt w a t u from
      funext (ha.sections _ _ _)]
    exact (hv _).comp (hu _)

omit [Countable X] [Countable E] in
theorem time_equiv {a : E → ℝ} (ha : Spaced w a) (t u : ℝ) :
    MeasurableEmbedding (sectionAt w a t u) := by
  let b : Config X E ≃ᵐ Config X E :=
    { toFun := sectionAt w a t u
      invFun := sectionAt w a (t+u) (-u)
      left_inv := by
        intro z
        rw [← ha.sections,add_neg_cancel,sectionAt,ha.zero]
      right_inv := by
        intro z
        have e := ha.sections (t+u) (-u) u z
        rw [add_neg_cancel_right,neg_add_cancel] at e
        rw [← e,sectionAt,ha.zero]
      measurable_toFun := ha.meas _ _
      measurable_invFun := ha.meas _ _ }
  exact b.measurableEmbedding

end PureHeat.Product
