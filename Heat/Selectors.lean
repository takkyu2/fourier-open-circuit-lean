module

public import Heat.Alphabet

/-! Selecting active gates in a lifted finite stencil. -/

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

theorem sector_meas (l : Size d) (e : Wire l) (t u : ℝ) :
    MeasurableSet {z : Env l | e ∈ hits z t u} := by
  simp only [hits,active_eq]
  exact PureHeat.Env.hit_meas (A:=fun z : Env l => phase d z.1.1)
    (fun e => ((measurable_pi_apply e.1).comp
      (measurable_subtype_coe.comp measurable_fst)).add_const _) _ _ _

def sector (R : Weights d) (j : Edge d) (t u : ℝ) : Weights d :=
  fun l i z => if line j l i ∈ hits z t u then R l i z else 0

theorem Minor.sector (w : Minor M R) (j : Edge d) (t u : ℝ) :
    Minor M (Charges.sector R j t u) := by
  refine ⟨w.nn,fun l i => Measurable.ite (sector_meas l _ t u) (w.meas l i) measurable_const,?_⟩
  intro l i z
  unfold Charges.sector
  split
  · exact w.size l i z
  · simpa using w.nn

def selected (t u : ℝ) (U : Finset (Edge d)) (a : Idx d) (i : SitesOf l) (z : Env l) :=
  ∃ j ∈ U, a ∈ mates j ∧ line j l i ∈ hits z t u

theorem select_insert (t u : ℝ) (U : Finset (Edge d)) (a : Idx d)
    (i : SitesOf l) (z : Env l) (j : Edge d) :
    selected t u (insert j U) a i z ↔
      (a ∈ mates j ∧ line j l i ∈ hits z t u) ∨ selected t u U a i z := by
  simp only [selected,exists_mem_insert]

theorem select_meas (t u : ℝ) (U : Finset (Edge d)) (a : Idx d) (i : SitesOf l) :
    MeasurableSet {z : Env l | selected t u U a i z} := by
  induction U using Finset.induction_on with
  | empty => simp [selected]
  | @insert j U _ ih =>
    simp only [select_insert,Set.ofPred_or]
    refine MeasurableSet.union ?_ ih
    by_cases p : a ∈ mates j
    · simpa only [p,true_and] using sector_meas l (line j l i) t u
    · simp [p]

theorem not_selected (hd : dimensions d) (q : u ≤ t+step) {z : Env l}
    (h : j ∉ U) (e : line j l i ∈ hits z t u) (p : a ∈ mates j) :
    ¬selected t u U a i z := by
  rintro ⟨k,hk,r,f⟩
  have c := ((PL.cover_shift l i).short z.1.2).spacing hd
  have m : j = k := node_unique (c.active_matching q) e f p r
  exact h (m ▸ hk)

end PureHeat.Charges
