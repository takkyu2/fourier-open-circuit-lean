module

public import Heat.Agreement

/-! Only temperatures in the initial window and one layer of neighbors enter the trace estimate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit Band Gibbs Classical
variable {d : ℕ} {T Q : Temperature d} {P : ℝ → Temperature d} {m U R τ D K ε B : ℝ}
  {l : Size d} {x y : Sites d} {c : SitesOf l → ℝ}

theorem matched_means (hd : dimensions d) (ha : short (geometry l) c)
    (g : Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (hr : 0 < R)
    (h : Wide l (B+1)) (gQ : Range Q m U)
    (p : ∀ y, Boxed (B+1) y → sampled Q R y = sampled T R y)
    (hx : Boxed B x) (s : Bool) :
    (|mean (preparation l R U Q c) (arrive (geometry l) c (-eps)) (s,reduce l x) -
      sampled T R x| ≤ startup K m U / R) ∧
    (|mean (preparation l R U Q c) (arrive (geometry l) c eps) (s,reduce l x) -
      sampled T R x| ≤ startup K m U / R) := by
  obtain ⟨I,b,hi⟩ := Gibbs.blocks (wiring (geometry l)) (inside c d 0) (s,reduce l x)
  have agree (y) (q : Boxed (B+1) y) :
      profile l Q R (reduce l y) = profile l T R (reduce l y) := by
    rw [h.profile_eq q,h.profile_eq q,p y q]
  have eq := agree x (hx.mono (by linarith))
  have z (i : Port (SitesOf l)) (hj : i ∈ I) : profile l Q R i.2 = profile l T R i.2 := by
    obtain ⟨y,a,k⟩ := (block_adj b hi hj).lift (covers l)
    rw [← k]; exact agree _ (hx.adj a)
  have e (i : Port (SitesOf l)) (hj : i ∈ I) :
      |beta U (profile l Q R i.2)-beta U (profile l Q R (reduce l x))| ≤ (K/R)/m^2 := by
    rw [z i hj,eq]; exact local_beta g hT hk hr h hx b hi i hj
  have f := pre_mean (original hd ha) (profile_range gQ l R) b hi e
  have k := exit_mean (original hd ha) (profile_range gQ l R) b hi e
  rw [entrance hd ha,departure hd ha,← h.profile_eq (hx.mono (by linarith)) T R,← eq,
    show startup K m U / R = (7*U^2/Gibbs.lower m U)*((K/R)/m^2) by unfold startup;ring]
  exact ⟨f,k⟩


theorem matched_start (hd : dimensions d) (ha : short (geometry l) c)
    (g : Range T m U) (hT : SlopeBound T K) (hk : 0 ≤ K) (hr : 0 < R)
    (h : Wide l (reach D τ R+1)) (gQ : Range Q m U)
    (p : ∀ y, Boxed (reach D τ R+1) y → sampled Q R y = sampled T R y) :
    Started T (startup K m U) D τ R (c ∘ reduce l) eps (chart l R U Q c) := by
  have v := profile_range gQ l R
  have : IsProbabilityMeasure (preparation l R U Q c) := conditional_prob hd ha v
  exact begun hd ha (covers l) (starting hd ha v).toStage
    (fun x hx s => (matched_means hd ha g hT hk hr h gQ p hx s).2) eps

def ScaledMS (U : ℝ) (P : ℝ → Temperature d)
    (F : ℝ → (l : Size d) → Sample (geometry l) → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ l in volumes d, Accuracy (localGibbs l U (P R) R) (F R l) a ε

end PureHeat.Lattice
