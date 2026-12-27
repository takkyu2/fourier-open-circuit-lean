module

public import Heat.LocalMoments

/-! Approximate a bounded Borel reading by one continuous reading on every large torus. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {X Y : Box l → ℝ} {F G : Reading J → ℝ}
open PureHeat.PL
variable {ν : ProbabilityMeasure (Relative d)} {𝒜 : Set (Family d)}

def singleMS (T : ℝ) (J : Finset (Sites d)) (F : Reading J → ℝ) (l : Size d) :=
  ms (equilibrium T l) (sampledAt J F l 0)

theorem as_zero (ht : 0 < T) (m : Measurable F) (h : Fits J l) (i : SitesOf l) :
    ms (equilibrium T l) (sampledAt J F l i) = singleMS T J F l :=
  (ms_push (view_mp ht h i) m).trans (ms_push (view_mp ht h 0) m).symm

theorem bounded_approx (ht : 0 < T) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (m : Measurable F) (k : ∀ x, |F x| ≤ B) (e : 0 < ε) :
    ∃ G : C(Reading J, ℝ), ∀ᶠ l in volumes d, singleMS T J (fun x => F x-G x) l ≤ ε := by
  have := localMeasure_prob ht J ν
  have f : MemLp F (ENNReal.ofReal 2) (localMeasure T J ν) := by
    simpa using bounded_lp m (μ:=localMeasure T J ν) (ae_of_all _ k)
  obtain ⟨G,h,_⟩ :=
    f.exists_boundedContinuous_integral_rpow_sub_le (by norm_num : (0:ℝ) < 2) (half_pos e)
  have r : ms (localMeasure T J ν) (fun x => F x-G x) ≤ ε/2 := by
    simpa only [ms,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h
  have u : Measurable (fun x => F x-G x) := m.sub G.continuous.measurable
  have w (x) : |F x-G x| ≤ B+‖G‖ :=
    (abs_sub _ _).trans (add_le_add (k x) ((Real.norm_eq_abs _).symm.trans_le
      (G.norm_coe_le_norm _)))
  refine ⟨⟨G,G.continuous⟩,?_⟩
  exact ((bounded_square_limit ht p u w).eventually (gt_mem_nhds
    (r.trans_lt (half_lt_self e)))).mono fun _ a => le_of_lt a

end PureHeat.Charges
