module

public import Heat.Unfold

/-! Changing the weight of a selected refinement by its reciprocal strip length. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Grid Classical
variable {p : Pair} {z : State} {c : Code} {r k : ℕ} {ψ : Code → ℝ} {v : ℝ}

def factor (r : ℕ) (ψ : Code → ℝ) (c : Code) :=
  if c.r = r then ψ c / c.len else 0

def score (r : ℕ) (ψ : Code → ℝ) (z : State) :=
  if h : regular z then factor r ψ h.choose else 0

theorem score_tile (hz : z ∈ tile c) (r : ℕ) (ψ : Code → ℝ) :
    score r ψ z = factor r ψ c := by
  have h : regular z := ⟨c,hz⟩
  rw [score,dite_eq_left h,tile_unique h.choose_spec hz]

@[fun_prop] theorem score_meas (r : ℕ) (ψ : Code → ℝ) :
    Measurable (score r ψ) := by
  intro s hs
  rw [← Set.inter_union_sdiff (score r ψ ⁻¹' s) covered]
  refine MeasurableSet.union ?_ ?_
  · rw [covered,Set.inter_iUnion]
    refine MeasurableSet.iUnion fun c => ?_
    by_cases h : factor r ψ c ∈ s
    · rw [Set.inter_eq_right.mpr (show tile c ⊆ score r ψ ⁻¹' s from
        fun z hz => by simpa only [Set.mem_preimage,score_tile hz] using h)]
      exact (tile_open c).measurableSet
    · rw [Set.eq_empty_of_forall_notMem (fun z (k : z ∈ score r ψ ⁻¹' s ∩ tile c) =>
        h (by simpa only [Set.mem_preimage,score_tile k.2] using k.1))]
      exact MeasurableSet.empty
  · have e : score r ψ ⁻¹' s \ covered = (fun _ : State => (0:ℝ)) ⁻¹' s \ covered := by
      ext z
      by_cases h : regular z <;> simp [covered_iff,score,h]
    rw [e]
    exact (measurable_const ‹MeasurableSet s›).diff covered_meas

theorem score_turn (h : clean z) (r : ℕ) (ψ : Code → ℝ) :
    score r ψ z = score r (ψ ∘ Code.rev) (flip (scatter z)) := by
  obtain ⟨c,hz⟩ := h.regular
  rw [score_tile hz,scatter_tile hz,score_tile (flip_tile hz)]
  simp only [factor,Function.comp_apply,Code.rev_len,Code.rev_rev]
  rfl


theorem score_one (hp : fuel p) (hv : v ∈ unit) (hk : k < width p r)
    (h : ∀ c, patch c p → c.r = r → c.k ≠ k → ψ c = 0) (F : Pair → ℝ) :
    (∫ u, score r ψ (p,u,v)*F (scatter (p,u,v)).1 ∂coin) =
      ψ (address p r k) * F ((address p r k).hit p) := by
  let a := address p r k
  have ha : patch a p := hp.address_patch r k hk
  let s := Gate.segment a.r a.N a.j a.k
  have m : MeasurableSet s := measurableSet_Ioo
  have g : s ⊆ unit := ha.row.inside ha.2.1
  have b : (fun u => score r ψ (p,u,v)*F (scatter (p,u,v)).1) =
      s.indicator (fun _ => (ψ a/a.len)*F (a.hit p)) := by
    funext u
    by_cases hu : u ∈ s
    · have z : (p,u,v) ∈ tile a := ⟨ha,hu,hv⟩
      rw [Set.indicator_of_mem hu,score_tile z,scatter_tile z,factor,ite_eq_left
        (show a.r = r from rfl)]
      rfl
    · rw [Set.indicator_of_notMem hu,score]
      suffices w : (if h : regular (p,u,v) then factor r ψ h.choose else 0) = 0 by rw [w,zero_mul]
      split
      next f =>
        have q : patch f.choose p := f.choose_spec.1
        unfold factor
        split
        next j =>
          have n : f.choose.k ≠ k := by
            intro i
            have x : a = f.choose := by unfold a;rw [← i,← j,q.index]
            exact hu (show (p,u,v) ∈ tile a by rw [x];exact f.choose_spec).2.1
          rw [h _ q j n,zero_div]
        next => rfl
      next => rfl
  rw [b,integral_indicator m,coin,Measure.restrict_restrict m,Set.inter_eq_left.mpr g,
    setIntegral_const,show s = Set.Ioo a.a (a.a+a.len) from a.segment_eq,
    Real.volume_real_Ioo,add_sub_cancel_left,max_eq_left ha.width.1.le,smul_eq_mul]
  change _ = ψ a * F (a.hit p)
  field_simp [ha.width.1.ne']

end PureHeat.Charges
