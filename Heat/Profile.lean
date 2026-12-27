module

public import Heat.Rectangles

/-! Initial profiles and explicit errors on every fixed microscopic dependence cone. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R B D K m U τ ε : ℝ}
  {l : Size d} {x y : Sites d}

variable {T : Temperature d}

theorem profile_range (g : Range T m U) (l : Size d) (R : ℝ) : Range (profile l T R) m U :=
  ⟨g.positive,g.ordered,fun _ => g.low _,fun _ => g.high _⟩

theorem Wide.profile_eq (h : Wide l B) (hx : Boxed B x) (T : Temperature d) (R : ℝ) :
    profile l T R (reduce l x) = sampled T R x := by
  rw [profile,h.exact hx]

theorem lift_dist (hT : SlopeBound T K) (hk : 0 ≤ K) (hr : 0 < R)
    (h : Wide l (B+1)) (hx : Boxed B x) {i : SitesOf l}
    (hi : Adj (geometry l) (reduce l x) i) :
    |profile l T R i - sampled T R x| ≤ K/R := by
  obtain ⟨y,g,rfl⟩ := hi.lift (covers l)
  rw [h.profile_eq (hx.adj g)]
  exact g.bound (div_nonneg hk hr.le) (hT.grad hr)

theorem local_beta (g : Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (hr : 0 < R)
    (h : Wide l (B+1)) (hx : Boxed B x)
    {S : Set (Links (SitesOf l) d)} {P : Finset (Port (SitesOf l))} {s : Bool}
    (b : Block (wiring (geometry l)) S P) (hi : (s,reduce l x) ∈ P) (i : Port (SitesOf l))
    (hj : i ∈ P) :
    |beta U (profile l T R i.2) - beta U (profile l T R (reduce l x))| ≤ (K/R)/m^2 := by
  refine ((profile_range g l R).beta_dist _ _).trans ?_
  rw [(h.mono (by linarith : B ≤ B+1)).profile_eq hx]
  exact div_le_div_of_nonneg_right (lift_dist hT hk hr h hx (block_adj b hi hj)) (sq_nonneg _)

def startup (K m U : ℝ) := (7*U^2/Gibbs.lower m U)*K/m^2

theorem startup_nonneg (K m U : ℝ) (h : 0 ≤ K) : 0 ≤ startup K m U := by
  unfold startup Gibbs.lower;positivity

variable {c : SitesOf l → ℝ}

abbrev preparation (l : Size d) (R U : ℝ) (T : Temperature d) (a : SitesOf l → ℝ) :=
  conditional U (profile l T R) (geometry l) a

abbrev chart (l : Size d) (R U : ℝ) (T : Temperature d) (a : SitesOf l → ℝ) :=
  lifted (reduce l) (measuredTrace (preparation l R U T a) (geometry l) a eps
    (arrive (geometry l) a eps))

theorem chart_mean (hd : dimensions d) (ha : short (geometry l) c)
    (R U : ℝ) (T : Temperature d) (t : ℝ) (x : Sites d) (s : Bool) :
    chart l R U T c t (s,x) =
      mean (preparation l R U T c) (arrive (geometry l) c t) (s,reduce l x) := by
  unfold chart lifted
  rw [trace_mean]
  simp only [arriving hd ha]

end PureHeat.Lattice
