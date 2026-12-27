module

public import Heat.ExteriorProduct
public import Heat.Matched
public import Heat.ScaleSpecification

/-! Separate the inner volume limit from the macroscopic error estimate. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial

open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

open Charges (Lift Wire Gas Edge uniformTime)
open Band Gate
variable {o : Place d} {e : Edge d}

variable {z : Input d}

variable {y : Row d} {S : Events d} {F : Gate.State → Gate.State}

variable {q : ℝ} {p : Place d → ℝ}

open Charges (Sector actualLaw Actual)

variable {D H : Finset (Sites d)} {m U R B : ℝ}
open Charges (Reads)

open Stats
variable {f h : Notice d}

open Gibbs
variable {P : Temperature d} {c : ℝ}

abbrev Test (d : ℕ) := (l : Size d) → Sample (geometry l) → ℝ

def Realized (U : ℝ) (F : Test d) :=
  ∃ f : Notice d, Nearby U f ∧ ∀ᶠ l in volumes d, F l = f l 0

variable {b₀ : ℝ} {F₀ : ℝ → Test d} {α : ℝ}

theorem Realized.error [NeZero d] (hd : dimensions d) (g : Range P m U) (hr : 0 < R)
    (hb : b₀ ∈ Set.Icc m U) (hc : HasCompactSupport fun x => P x-b₀)
    {A : Test d} (p : Realized U A) (α : ℝ) :
    ∃ w, Tendsto (fun l => ms (localGibbs l U P R) (fun z => A l z - α)) (volumes d)
      (𝓝 w) := by
  obtain ⟨f,p,k⟩ := p
  obtain ⟨w,u⟩ := (p.minus (near_const g.upper α)).second hd g hr hb hc
  refine ⟨w,u.congr' ?_⟩
  filter_upwards [k] with l h
  rw [h]

theorem iterate_local [NeZero d] (hd : dimensions d) {A : ℝ → Temperature d}
    (g : ∀ R, Range (A R) m U)
    (hb : b₀ ∈ Set.Icc m U) (hc : ∀ R, HasCompactSupport fun x => A R x-b₀)
    (p : ∀ R > 0, Realized U (F₀ R)) (h : ScaledMS U A F₀ α) :
    Ordered U A F₀ α := by
  choose! w k using fun R (hr : 0 < R) => (p R hr).error hd (g R) hr hb (hc R) α
  refine ⟨w,k,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [h (ε/2) (half_pos he),eventually_gt_atTop (0:ℝ)] with R q r
  have a : 0 ≤ w R := ge_of_tendsto (k R r) (Eventually.of_forall fun _ => ms_pos _ _)
  have b : w R ≤ ε/2 := le_of_tendsto (k R r) (q.mono fun _ z => z.bound)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg a]
  exact b.trans_lt (half_lt_self he)

theorem iterate [NeZero d] (hd : dimensions d) (g : Range P m U)
    (hb : b₀ ∈ Set.Icc m U) (hc : HasCompactSupport fun x => P x-b₀)
    (p : ∀ R > 0, Realized U (F₀ R)) (h : MeanSquare U P F₀ α) :
    Iterated U P F₀ α :=
  iterate_local (A:=fun _ => P) hd (fun _ => g) hb (fun _ => hc) p h

end PureHeat.Spatial
