module

public import Heat.Baker

/-! Liouville volume, including the countable assembly of disjoint charts. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gate

open Set

theorem dilate (a : ℝ) (ha : 0 < a) : MeasurePreserving
    (Prod.map (fun t : ℝ => a⁻¹ * t) (fun t : ℝ => a * t))
    (volume : Measure Pair) volume := by
  refine ⟨by fun_prop, ?_⟩
  change Measure.map _ ((volume : Measure ℝ).prod volume) = (volume : Measure ℝ).prod volume
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left (inv_ne_zero ha.ne'), Real.map_volume_mul_left ha.ne',
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,inv_inv,abs_of_pos ha,
    abs_of_pos (inv_pos.mpr ha), ENNReal.ofReal_inv_of_pos ha, ENNReal.mul_inv_cancel
      (by positivity) ENNReal.ofReal_ne_top,one_smul]

theorem Code.lift (c : Code) (h : 0 < c.len) : MeasurePreserving c.act volume volume := by
  have ha : MeasurePreserving c.hit volume volume := by
    unfold hit
    simp only [sub_eq_add_neg]
    exact
      (measurePreserving_add_right volume (-c.d)).prod (measurePreserving_add_right volume c.d)
  have hb : MeasurePreserving c.tape volume volume := by
    have t₁ : MeasurePreserving (Prod.map (fun t => t + -c.a) (id : ℝ → ℝ)) volume volume :=
      (measurePreserving_add_right volume (-c.a)).prod (MeasurePreserving.id volume)
    have t₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) (fun t => c.rev.a + t)) volume volume :=
      (MeasurePreserving.id volume).prod (measurePreserving_add_left volume c.rev.a)
    have e : c.tape = Prod.map (id : ℝ → ℝ) (fun t => c.rev.a + t) ∘
        (Prod.map (fun t : ℝ => c.len⁻¹*t) (fun t => c.len*t)) ∘
        (Prod.map (fun t => t + -c.a) (id : ℝ → ℝ)) := by
      ext <;> simp [tape, div_eq_inv_mul, sub_eq_add_neg]
    rw [e]
    exact t₂.comp ((dilate c.len h).comp t₁)
  exact ha.prod hb

theorem flip_preserving : MeasurePreserving flip volume volume :=
  (MeasurePreserving.id volume).prod Measure.measurePreserving_swap

def bridge (z : State) : State := flip (scatter z)
def covered : Set State := ⋃ c, tile c

theorem covered_iff (z : State) : z ∈ covered ↔ regular z := Set.mem_iUnion

theorem covered_meas : MeasurableSet covered :=
  MeasurableSet.iUnion fun c => (tile_open c).measurableSet

theorem across (s : Set State) (c : Code) :
    bridge ⁻¹' s ∩ tile c = (flip ∘ c.act) ⁻¹' s ∩ tile c := by
  ext z
  by_cases h : z ∈ tile c
  · simp [h,bridge,scatter_tile h]
  · simp [h]

theorem outside (s : Set State) : bridge ⁻¹' s \ covered = s \ covered := by
  ext z
  by_cases h : regular z
  · simp [covered_iff,h]
  · simp [covered_iff,h,bridge,scatter,flip_flip]

theorem Code.act_meas (c : Code) : Measurable c.act := by
  unfold act hit tape
  fun_prop

@[fun_prop] theorem bridge_meas : Measurable bridge := by
  intro s hs
  rw [← inter_union_sdiff (bridge ⁻¹' s) covered, outside, covered, inter_iUnion]
  refine MeasurableSet.union (MeasurableSet.iUnion fun c => ?_) (hs.diff covered_meas)
  rw [across]
  exact ((flip_preserving.measurable.comp c.act_meas) hs).inter (tile_open _).measurableSet

theorem tile_mass (s : Set State) (hs : MeasurableSet s) (c : Code) :
    volume (bridge ⁻¹' s ∩ tile c) = volume (s ∩ tile c.rev) := by
  by_cases hc : (tile c).Nonempty
  · obtain ⟨y,hy⟩ := hc
    have hl := (patch.width hy.1).1
    have h : bridge ⁻¹' s ∩ tile c = (flip ∘ c.act) ⁻¹' (s ∩ tile c.rev) := by
      rw [across]
      ext z
      have iff : z ∈ tile c ↔ flip (c.act z) ∈ tile c.rev := by
        refine ⟨flip_tile,?_⟩
        intro ht
        have hrev := flip_tile ht
        rw [Code.inverse hl,Code.rev_rev] at hrev
        exact hrev
      simp only [mem_inter_iff, Set.mem_preimage, Function.comp_apply, iff]
    rw [h]
    exact (flip_preserving.comp (c.lift hl)).measure_preimage
      (hs.inter (tile_open _).measurableSet).nullMeasurableSet
  · have h' : ¬(tile c.rev).Nonempty := fun ⟨z,h⟩ => hc ⟨_,flip_tile h⟩
    simp [Set.not_nonempty_iff_eq_empty.mp hc,Set.not_nonempty_iff_eq_empty.mp h']

theorem cover_mass (s : Set State) (hs : MeasurableSet s) :
    volume (s ∩ covered) = ∑' c, volume (s ∩ tile c) := by
  rw [covered,inter_iUnion]
  refine measure_iUnion ?_ (fun c => hs.inter (tile_open c).measurableSet)
  intro i j h
  exact disjoint_left.mpr fun _ a b => h (tile_unique a.2 b.2)

theorem bridge_preserving : MeasurePreserving bridge volume volume := by
  refine ⟨bridge_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply bridge_meas hs,
    ← measure_inter_add_sdiff (bridge ⁻¹' s) covered_meas,
    ← measure_inter_add_sdiff s covered_meas, outside,
    cover_mass _ (bridge_meas hs), cover_mass _ hs]
  congr 1
  let e : Code ≃ Code := ⟨Code.rev,Code.rev,Code.rev_rev,Code.rev_rev⟩
  exact (tsum_congr (tile_mass s hs)).trans (e.tsum_eq (fun c => volume (s ∩ tile c)))

theorem volume_preserving : MeasurePreserving scatter volume volume :=
  flip_preserving.comp bridge_preserving

@[fun_prop] theorem measurable_scatter : Measurable scatter := volume_preserving.measurable

end PureHeat.Gate
