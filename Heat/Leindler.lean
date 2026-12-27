module

public import Heat.Quantile

/-! The midpoint Prékopa–Leindler inequality on the line by differentiating a quantile midpoint. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open Real
open Set (Ioo)

def half {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) := (2:ℝ)⁻¹ • (x+y)

theorem amgm {a b x y h : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hn : 0 ≤ h) (hr : x*y ≤ h^2) :
    √(a*b) ≤ h*((a/x+b/y)/2) := by
  have q : (a/x)*(b/y) ≤ ((a/x+b/y)/2)^2 := by nlinarith [sq_nonneg (a/x-b/y)]
  rw [Real.sqrt_le_iff,mul_pow]
  refine ⟨by positivity,?_⟩
  calc
    _ = x*y*((a/x)*(b/y)) := by field_simp
    _ ≤ _ := mul_le_mul hr q (by positivity) (sq_nonneg _)

theorem from_open {c z : ℝ} (k : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, u ≤ v →
    c*(v-u) ≤ z) : c ≤ z := by
  have t : Tendsto (fun r : ℝ => c*((1-r)-r)) (𝓝[>] 0) (𝓝 c) := by
    have e : Continuous (fun r : ℝ => c*((1-r)-r)) := by fun_prop
    simpa using e.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  refine le_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num))] with r hr g
  change 0 < r at hr
  change r < 1/2 at g
  exact k r ⟨hr,by linarith⟩ (1-r) ⟨by linarith,by linarith⟩ (by linarith)

theorem line {f g h : ℝ → ℝ} (hf : Density f) (hg : Density g) (hh : Density h)
    (k : ∀ x y, f x * g y ≤ h (half x y)^2) :
    (∫ x, f x) * (∫ x, g x) ≤ (∫ x, h x)^2 := by
  change mass f * mass g ≤ (mass h)^2
  rcases hf.mass_nn.eq_or_lt with e|p
  · rw [← e,zero_mul];exact sq_nonneg _
  rcases hg.mass_nn.eq_or_lt with e|q
  · rw [← e,mul_zero];exact sq_nonneg _
  obtain ⟨a,b,hab,kf⟩ := hf.span
  obtain ⟨u,v,huv,kg⟩ := hg.span
  let c := √(mass f*mass g)
  let m (t : ℝ) := (takeAt f a t + takeAt g u t)/2
  let r (t : ℝ) := cum h 0 (m t) - t*c
  have der (t) (ht : t ∈ Ioo (0:ℝ) 1) : ∃ s, 0 ≤ s ∧ HasDerivAt r s t := by
    obtain ⟨x,j⟩ := hf.quant p hab kf ht
    obtain ⟨y,l⟩ := hg.quant q huv kg ht
    have e := ((hh.der 0 (m t)).comp t ((j.add l).div_const 2)).sub
      ((hasDerivAt_id' t).mul_const c)
    refine ⟨_,?_,e⟩
    rw [one_mul]
    apply sub_nonneg.mpr
    refine amgm p q x y (hh.nn _) ?_
    rw [show m t = half (takeAt f a t) (takeAt g u t) by simp [m,half,div_eq_inv_mul]]
    exact k _ _
  have mono : MonotoneOn r (Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo ..)
    · intro t ht
      obtain ⟨_,_,d⟩ := der t ht
      exact d.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,_,d⟩ := der t (interior_subset ht)
      exact d.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_,e,d⟩ := der t (interior_subset ht)
      rwa [d.deriv]
  refine (Real.sqrt_le_iff.mp (show c ≤ mass h from ?_)).2
  apply from_open
  intro t ht s hs ts
  have w := mono ht hs ts
  unfold r at w
  linarith [hh.osc 0 (m t) (m s)]

end PureHeat.PL
