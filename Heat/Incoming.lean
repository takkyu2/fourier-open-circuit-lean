module

public import Heat.NearPair

/-! An exact two-term formula for a physical initial energy tag. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {p : Bool} {j : Port X} {L D : ℤ}

theorem before_first (hd : dimensions d) (ha : short b a) (i : Port X) (u : ℝ)
    {r : ℤ} (p : r < first hd ha u i) : tick b a r i ≤ u :=
  le_of_not_gt fun q => (not_le_of_gt p) (soonest hd ha q)

variable [Fintype X]
theorem before_tag (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hy : 0 ≤ t) (c : Coeff X) (k : t+2*eps ≤ n*step) (i : Port X) :
    pairing c (answer T b a (-eps) t i) =
      taggedFrom b a c t n i (first hd ha (-eps) i) := by
  have y := before_first hd ha i (-eps) (show first hd ha (-eps) i - 1 < first hd ha (-eps) i by omega)
  rw [taggedFrom,G_right (by linarith),sub_self,zero_mul,sub_zero,
    tag_energy hd ha ht c (by linarith) (by linarith : t+eps ≤ -eps+n*step)]
  rfl

theorem two_tags (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hy : 0 ≤ t) (c : Coeff X) (k : t+2*eps ≤ n*step) (i : Port X) :
    let z := first hd ha (-eps) i
    let u := G (-tick b a z i)
    pairing c (Response.response T b a t i) =
      (1-u)*taggedFrom b a c t n i z + u*taggedFrom b a c t n i (z+1) := by
  dsimp only
  rw [pair_response hd ha ht,before_tag hd ha ht hy c k]
  rcases port_cases (wiring b) (inside a d 0) i with r|⟨e,he,p,rfl⟩
  · have u := upcoming hd ha (-eps) i
    have y : idle (wiring b) (active (phase d a) (-eps) eps) i := by
      simpa [inside] using r
    have v := idle_tick _ y u
    rw [fraction,shade_off r,G_left (by linarith)]
    ring
  · obtain ⟨m,q⟩ := he
    have g : center a e m ∈ Set.Ioc (-eps) eps := by
      simpa only [Lattice.center,zero_sub,zero_add] using q
    rw [pulse_value hd ha (e:=e) (m:=m) q,after_tag hd ha ht hy g p c k,
      (current_visit hd ha g (by norm_num [eps,step]) p).1,tick_node,zero_sub]

end PureHeat.Reply
