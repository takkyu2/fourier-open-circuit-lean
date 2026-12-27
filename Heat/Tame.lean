module

public import Heat.FromTwoCuts

/-! Square-integrable bounds on all sufficiently large coupled samples. -/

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

abbrev Reading (d : ℕ) := Place d → ℝ → Input d → ℝ

def Tame (x : Relative d) (T : ℝ) (f : Reading d) :=
  ∃ A : Input d → ℝ, MemLp A 2 (rand T d) ∧
    ∀ᶠ o in approach x, ∀ r z, safe z.1 → |f o r z| ≤ A z

variable {f h : Reading d}

theorem Tame.controls (p : Tame x T f)
    (q : ∀ o r z, safe z.1 → |h o r z| ≤ |f o r z|) : Tame x T h := by
  obtain ⟨A,m,g⟩ := p
  exact ⟨A,m,g.mono fun o u r z k => (q o r z k).trans (u r z k)⟩

theorem Tame.plus (p : Tame x T f) (q : Tame x T h) :
    Tame x T (fun o r z => f o r z + h o r z) := by
  obtain ⟨A,m,g⟩ := p
  obtain ⟨B,n,k⟩ := q
  refine ⟨_,m.add n,?_⟩
  filter_upwards [g,k] with o a b r z u
  exact (abs_add_le _ _).trans (add_le_add (a r z u) (b r z u))

theorem Tame.scale (p : Tame x T f) (c : ℝ) :
    Tame x T (fun o r z => c * f o r z) := by
  obtain ⟨A,m,g⟩ := p
  refine ⟨_,m.const_mul |c|,?_⟩
  filter_upwards [g] with o a r z u
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (a r z u) (abs_nonneg c)

theorem tame_sum {J : Type*} (D : Finset J) {u : J → Reading d}
    (p : ∀ i ∈ D, Tame x T (u i)) : Tame x T (fun o r z => ∑ i ∈ D, u i o r z) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨0,MemLp.zero,Eventually.of_forall fun o r z _ => ?_⟩
    simp
  | @insert i D h ih =>
    simp_rw [sum_insert h]
    exact (p i (mem_insert_self ..)).plus (ih fun j hj => p j (mem_insert_of_mem hj))

theorem tame_const (ht : 0 < T) (x : Relative d) (c : ℝ) :
    Tame x T (fun _ _ _ => c) := by
  have := prob_eq (Sites d) (Edge d) ht
  exact ⟨_,memLp_const |c|,Eventually.of_forall fun _ _ _ _ => le_rfl⟩

end PureHeat.Spatial
