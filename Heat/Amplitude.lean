module

public import Heat.Mixture

/-! Uniform control at both flat endpoints of the band. No singularity in the oscillator speed. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

open Clock Circuit Classical

namespace Band

def SmoothBound (L : ℝ) := ∀ x y, |g x - g y| ≤ L * |x-y|

theorem smoothBound : ∃ L, 0 < L ∧ SmoothBound L := by
  have h : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -eps) (b := eps)) ?_
    intro x hx
    exact ⟨le_of_not_gt fun h => hx (g_off (.inl h.le)),
      le_of_not_gt fun h => hx (g_off (.inr h.le))⟩
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h (g_smooth 1) (by simp)
  refine ⟨L+1,by positivity,fun x y => ?_⟩
  have b := hl.dist_le_mul x y
  simp only [Real.dist_eq] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

theorem ratio {L : ℝ} (hl : 0 < L) (h : SmoothBound L) (x : ℝ) :
    g x ^ 2 ≤ 4*L*G x ∧ g x ^ 2 ≤ 4*L*(1-G x) := by
  let r := g x / (2*L)
  have hr : 0 ≤ r := div_nonneg (g_nonneg _) (by positivity)
  have hL : L * r = g x / 2 := by unfold r; field_simp
  have small (y : ℝ) (hy : |x-y| ≤ r) : g x / 2 ≤ g y := by
    have e := (h x y).trans (mul_le_mul_of_nonneg_left hy hl.le)
    linarith [(abs_le.mp e).2]
  have b (a : ℝ) (ha : a ≤ x) (hb : x ≤ a+r) : r*(g x/2) ≤ G (a+r) - G a := by
    have p := intervalIntegral.integral_mono_on (show a ≤ a+r by linarith)
      (intervalIntegrable_const (c := g x/2)) (g_int _ _) (fun y hy =>
        small y (by rw [abs_le];constructor <;> linarith [hy.1,hy.2]))
    rwa [integral_g,intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at p
  have b₀ := b (x-r) (by linarith) (by linarith)
  rw [sub_add_cancel] at b₀
  have b₁ := b x le_rfl (by linarith)
  have p : r*(g x/2) ≤ G x := by linarith [(G_range (x-r)).1]
  have q : r*(g x/2) ≤ 1-G x := by linarith [(G_range (x+r)).2]
  unfold r at p q
  field_simp at p q
  constructor <;> linarith

theorem continuum {L x y : ℝ} (hl : 0 < L) (h : SmoothBound L) (t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (g t * (y-x))^2 ≤
      4*L*(x+y)*((1-G t)*x + G t*y) := by
  obtain ⟨p,q⟩ := ratio hl h t
  obtain ⟨hg,hg'⟩ := G_range t
  have p₁ := mul_le_mul_of_nonneg_right p (sq_nonneg y)
  have p₂ := mul_le_mul_of_nonneg_right q (sq_nonneg x)
  have p₃ : 0 ≤ g t ^ 2 * x * y := by positivity
  linarith [show 0 ≤ L*x*y by positivity]

end Band

namespace Lattice
open Band

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {L : ℝ} {z : PhaseSpace X d}

theorem rate_sq (hd : dimensions d) (ha : short b a) (hz : safe z) (hl : 0 < L)
    (h : SmoothBound L) (side : Bool) (i : X) (t : ℝ) :
    rate b a side i t z ^ 2 ≤
      4*L*(port side i (front b a t z) + port side i (back b a t z))*component b a side i t z := by
  have f : 0 < port side i (front b a t z) := port_pos (mesh_safe hd ha _ _ hz) ..
  have q : 0 < port side i (back b a t z) := port_pos (mesh_safe hd ha _ _ hz) ..
  by_cases p : Wiring.onPort (endAt b side) (inside a d t) i
  · obtain ⟨e,he,rfl⟩ := p
    obtain ⟨r,s⟩ := side_band hd ha he side z
    obtain ⟨m,hm⟩ := he
    rw [r,s,part,tone_eq (ha.spacing hd) g hm,tone_eq (ha.spacing hd) G hm]
    exact Band.continuum hl h _ f.le q.le
  · have c := component_pos hd ha hz side i t
    rw [(side_clear hd ha p z).2,zero_pow (by decide : 2 ≠ 0)]
    positivity

end Lattice

end PureHeat
