module

public import Heat.Empirical

/-! Joint limits at finitely many times and tests, with no angular or thermal independence between observations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R B D K m U τ ε : ℝ}
  {l : Size d} {x y : Sites d}

variable {T : Temperature d}

variable {I : Type*} {F G : ℝ → (l : Size d) → Sample (geometry l) → ℝ} {v z : ℝ}

theorem ScaledMS.add {P : ℝ → Temperature d}
    (hd : dimensions d) (g : ∀ R, Range (P R) m U)
    (h : ScaledMS U P F v) (k : ScaledMS U P G z) :
    ScaledMS U P (fun R l x => F R l x + G R l x) (v+z) := by
  intro ε he
  have r : 0 < ε/4 := by positivity
  filter_upwards [h _ r,k _ r] with R a b
  filter_upwards [a,b] with l ha hb
  have := localGibbs_prob hd (g R) l R
  exact (ha.add hb).mono (by linarith)

theorem MeanSquare.add (hd : dimensions d) (g : Range T m U)
    (h : MeanSquare U T F v) (k : MeanSquare U T G z) :
    MeanSquare U T (fun R l x => F R l x + G R l x) (v+z) :=
  ScaledMS.add (P:=fun _ => T) hd (fun _ => g) h k

theorem simultaneous [Finite I] {F : I → ℝ → (l : Size d) → Sample (geometry l) → ℝ}
    {v : I → ℝ} (h : ∀ i, MeanSquare U T (F i) (v i)) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d,
      ∀ i, Accuracy (localGibbs l U T R) (F i R l) (v i) ε := by
  have a := eventually_all.mpr (fun i => h i ε he)
  exact a.mono fun _ ha => eventually_all.mpr ha

theorem joint_diffusion [Finite I] [NeZero d] (hd : dimensions d) (g : Range T m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) {τ : I → ℝ} (ht : ∀ i, 0 ≤ τ i)
    {ψ : I → Space d → ℝ} (hψ : ∀ i, Continuous (ψ i)) (hc : ∀ i, HasCompactSupport (ψ i))
    (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ∀ i,
      Accuracy (localGibbs l U T R) (heatTest (ψ i) (τ i) R l) (heatIntegral T (ψ i) (τ i)) ε :=
  simultaneous (fun i => diffusion hd g hT hk (ht i) (hψ i) (hc i)) he

end PureHeat.Lattice
