module

public import Heat.LocalTails

/-! L² approximation of unbounded local readings with a single continuous test. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {X Y : Box l → ℝ} {F G : Reading J → ℝ}
open PureHeat.PL
variable {ν : ProbabilityMeasure (Relative d)} {𝒜 : Set (Family d)}

theorem continuous_local (ht : 0 < T) (G : C(Reading J, ℝ)) (l : Size d) :
    LocalL2 T l J G :=
  bounded_local ht G.continuous.measurable
    (fun x => (Real.norm_eq_abs _).symm.trans_le (G.norm_coe_le_norm x)) l

theorem read_approx (ht : 0 < T) (p : Tendsto periodLaw (volumes d) (𝓝 ν))
    (m : Measurable F) (a : MemLp F 2 (localMeasure T J ν))
    (b : ∀ᶠ l in volumes d, LocalL2 T l J F)
    (k : Tendsto (singleMS T J F) (volumes d) (𝓝 (ms (localMeasure T J ν) F))) (e : 0 < ε) :
    ∃ G : C(Reading J, ℝ), ∀ᶠ l in volumes d, singleMS T J (fun x => F x-G x) l ≤ ε := by
  obtain ⟨n,h⟩ := local_tail ht p m a b k (show 0 < ε/4 by positivity)
  obtain ⟨G,w⟩ := bounded_approx ht p (limited_meas m n) (limited_le F n)
    (show 0 < ε/4 by positivity)
  refine ⟨G,?_⟩
  filter_upwards [h,w,b] with l u v z
  have q := bounded_local ht (limited_meas m n) (limited_le F n) l
  have g := continuous_local ht G l
  have f := ms_add_bound ((z 0).minus (q 0)).lp ((q 0).minus (g 0)).lp
  simp only [sub_add_sub_cancel] at f
  exact f.trans (show 2 * (singleMS T J (fun x => F x - limited F n x) l +
    singleMS T J (fun x => limited F n x-G x) l) ≤ ε by linarith)

end PureHeat.Charges
