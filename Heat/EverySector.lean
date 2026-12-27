module

public import Heat.PairingLinear

/-! Removing the time-window restriction with an exact partition of the environments. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

def During (R : Weights d) (j : Edge d) (t u : ℝ) :=
  ∀ l i z, line j l i ∉ hits z t u → R l i z = 0

def exceptDuring (R : Weights d) (j : Edge d) (t u : ℝ) : Weights d :=
  fun l i z => if line j l i ∈ hits z t u then 0 else R l i z

theorem Minor.exceptDuring (w : Minor M R) (j : Edge d) (t u : ℝ) :
    Minor M (Charges.exceptDuring R j t u) := by
  refine ⟨w.nn,fun l i => Measurable.ite (sector_meas l _ t u) measurable_const (w.meas l i),?_⟩
  intro l i z
  unfold Charges.exceptDuring
  split
  · simpa using w.nn
  · exact w.size l i z

theorem During.restrict (a : During R j t u) (s : ℝ) :
    During (exceptDuring R j t s) j s u := by
  intro l i z g
  unfold exceptDuring
  split
  · rfl
  next k =>
    apply a l i z
    rintro ⟨n,p,q⟩
    exact (le_or_gt (phase _ z.1.1 (line j l i) + n) s).elim (fun y => k ⟨n,p,y⟩) (fun y => g ⟨n,y,q⟩)

theorem sectors (w : Minor M R) (j : Edge d) (P : Weights d → Prop)
    (p : ∀ r q W, r ≤ q → q ≤ r+step → Minor M W → During W j r q → P W)
    (a : ∀ W V, Minor M W → Minor M V → P W → P V → P (W+V)) : P R := by
  have k (t u : ℝ) (h : t ≤ u) : ∀ W, Minor M W → During W j t u → P W := by
    refine byIntervals (fun t u => ∀ W, Minor M W → During W j t u → P W)
      (fun t u h g W => p t u W h g) ?_ h
    intro t s u _ _ x y W m d
    have e : W = sector W j t s + exceptDuring W j t s := by
      funext l i z; simp only [Pi.add_apply,sector,exceptDuring];split <;> simp
    rw [e]
    apply a _ _ (m.sector j t s) (m.exceptDuring j t s)
    · apply x _ (m.sector j t s)
      intro l i z f
      simp [sector,f]
    · exact y _ (m.exceptDuring j t s) (d.restrict s)
  apply k 0 1 zero_le_one R w
  intro l i z g
  exfalso
  apply g
  let b := phase d z.1.1 (line j l i)
  refine ⟨⌊-b⌋+1,?_⟩
  change 0 < b+((⌊-b⌋+1:ℤ):ℝ) ∧ b+((⌊-b⌋+1:ℤ):ℝ) ≤ 1
  push_cast
  constructor <;> linarith [Int.floor_le (-b),Int.lt_floor_add_one (-b)]

end PureHeat.Charges
