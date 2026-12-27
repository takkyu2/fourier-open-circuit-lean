module

public import Heat.BorelNear
public import Heat.LimitTail

/-! A convergent single-window second moment controls the truncation error on all large tori. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {X Y : Box l → ℝ} {F G : Reading J → ℝ}
open PureHeat.PL
variable {ν : ProbabilityMeasure (Relative d)} {𝒜 : Set (Family d)}

theorem all_L2 (ht : 0 < T) (m : Measurable F)
    (b : ∀ᶠ l in volumes d, MemLp (fun x => F (view J 0 x)) 2 (equilibrium T l)) :
    ∀ᶠ l in volumes d, LocalL2 T l J F := by
  filter_upwards [b,fits_large J] with l k u i
  have v := view_mp ht u 0
  have a : MemLp F 2 (localMeasure T J (periodLaw l)) := by
    rw [← v.map_eq,memLp_map_measure_iff m.aestronglyMeasurable v.measurable.aemeasurable]
    exact k
  exact ⟨m.comp (meas_view J i),a.comp_measurePreserving (view_mp ht u i)⟩

theorem local_tail (ht : 0 < T) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (m : Measurable F) (a : MemLp F 2 (localMeasure T J ν))
    (b : ∀ᶠ l in volumes d, LocalL2 T l J F)
    (k : Tendsto (singleMS T J F) (volumes d) (𝓝 (ms (localMeasure T J ν) F))) (e : 0 < ε) :
    ∃ n : ℕ, ∀ᶠ l in volumes d, singleMS T J (fun x => F x-limited F n x) l ≤ ε := by
  obtain ⟨n,w⟩ := ((limited_limit m a).eventually (gt_mem_nhds e)).exists
  rw [limited_ms m a] at w
  have h := k.sub (bounded_square_limit ht p (limited_meas m n) (limited_le F n))
  refine ⟨n,?_⟩
  filter_upwards [b,h.eventually (gt_mem_nhds w)] with l h g
  have q (z : Box l) : limited (sampledAt J F l 0) n z = limited F n (view J 0 z) := by
    by_cases c : |F (view J 0 z)| ≤ n <;> simp [limited,sampledAt,c]
  have r := limited_ms (h 0).meas (h 0).lp n
  unfold ms at r
  simp_rw [q] at r
  exact r.trans_le (le_of_lt g)

end PureHeat.Charges
