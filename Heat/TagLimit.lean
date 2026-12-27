module

public import Heat.EqualTag
public import Heat.TagMix
public import Heat.PhysicalMean

/-! Thermal kernel from a single physical source, deterministic in the entire height environment. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Band Gibbs PureHeat.Lattice Classical
variable {d : ℕ} {l : Size d} {T τ K R B ε : ℝ} {ψ : Temperature d}
    {a : SitesOf l → ℝ} {x : Sites d}

def data (l : Size d) (ψ : Temperature d) (R : ℝ) : Coeff (SitesOf l) :=
  fun i => profile l ψ R i.2

theorem partial_distance (hk : 0 ≤ K) (hp : SlopeBound ψ K) (hr : 0 < R)
    (h : Wide l (B+1)) (hx : Boxed B x) (s : Bool) (t : ℝ)
    {r : Coeff (SitesOf l)} (hv : r (s,reduce l x) ∈ Set.Icc (0:ℝ) 1) :
    |partialAvg (wiring (geometry l)) (inside a d t) r (data l ψ R) (s,reduce l x) -
      sampled ψ R x| ≤ K/R := by
  have e : data l ψ R (s,reduce l x) = sampled ψ R x :=
    (h.mono (by linarith : B ≤ B+1)).profile_eq hx _ _
  rw [← e]
  refine partial_estimate hv ?_
  rw [e]
  exact lift_dist hp hk hr h hx (mate_adj _ _ t (s,reduce l x))

theorem at_origin (R : ℝ) : position (d:=d) R 0 = 0 := by ext;simp

theorem root_site (l : Size d) : reduce l 0 = 0 := by ext1 j;simp [reduce]

variable [NeZero d]

theorem tagged (hd : dimensions d) (hT : 0 < T) (ht : 0 ≤ τ)
    (hk : 0 ≤ K) (hp : SlopeBound ψ K) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ∀ {a}, short (geometry l) a → ∀ s,
      |pairing (data l ψ R) (response T (geometry l) a (R^2*τ) (s,0)) -
        theta ψ 0 τ| ≤ ε := by
  have z : Tendsto (fun R : ℝ => K/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [uniform_output hd K 0 τ hk hp he,eventual_read ht,
    z.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with R f u k hr
  filter_upwards [eventually_wide d (reach 0 τ R+1)] with l hl a ha s
  have hx : Boxed (0*R) (0 : Sites d) := by intro j;simp
  have y (t : ℝ) (h : t ≤ R^2*τ-eps) (e : |eps+t| ≤ 4) :
      |pairing (data l ψ R) (answer T (geometry l) a t (R^2*τ) (s,0)) -
        theta ψ 0 τ| ≤ ε := by
    obtain ⟨v,p,hp',w,q⟩ := reverse_answer hd ha hT h (s,0) (data l ψ R)
    have g : Started ψ K 0 τ R ((reverseHeights d a) ∘ reduce l) v (lifted (reduce l) p) := by
      refine ⟨(covers l).short (reverse_short ha),(covers l).motion hp',?_⟩
      rintro ⟨b,x⟩ h₁
      unfold lifted
      rw [w]
      exact partial_distance hk hp hr hl h₁ b (R^2*τ) (fraction_range hd ha _ _)
    have r := f g ⟨ht,le_rfl⟩ hx (u:=v+(R^2*τ-eps-t)) (by linarith) (by
      rw [abs_le];constructor <;> linarith [abs_le.mp e]) s
    rw [at_origin,lifted,root_site] at r
    rw [q];exact r
  rw [pair_response hd ha hT]
  refine convex_error (fraction_range hd ha _ _) (y _ (by nlinarith [mul_nonneg (sq_nonneg R) ht])
    (by norm_num)) ?_
  rcases u with h|h
  · have e₀ : τ = 0 := (mul_eq_zero.mp h).resolve_left (by positivity)
    rw [h,at_start hd ha hT, e₀,theta_zero ψ.continuous]
    have r : Boxed (reach 0 τ R) (0:Sites d) :=
      hx.mono (by unfold reach; linarith [mul_nonneg ht (sq_nonneg R)])
    have b := partial_distance (a:=a) hk hp hr hl r s 0
      (r:=fun i => 1-fraction (geometry l) a 0 i) (by
        have v := fraction_range hd ha 0 (s,reduce l 0)
        exact ⟨by linarith [v.2],by linarith [v.1]⟩)
    rw [root_site,sampled,at_origin] at b
    exact b.trans k.le
  · exact y _ (by linarith) (by norm_num [eps])

end PureHeat.Response
