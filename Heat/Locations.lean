module

public import Heat.OneEdit
public import Heat.CoverTest
public import Heat.RootStationary

/-! Fixed finite offsets on arbitrarily shaped tori. -/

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

def left (j : Edge d) := Stats.A (wiring (axes d)) j
def right (j : Edge d) := Stats.B (wiring (axes d)) j
def mates (j : Edge d) := dual (wiring (axes d)) j

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

theorem loc_inj (a : Idx d) (l : Size d) : Function.Injective (loc a l) := by
  intro i k h
  exact add_left_cancel (congrArg Prod.snd h : reduce l a.2+i = reduce l a.2+k)

@[simp] theorem loc_left (j : Edge d) (l : Size d) (i : SitesOf l) :
    loc (left j) l i = Stats.A (net l) (line j l i) :=
  Reply.project_node (PL.cover_shift l i) j false

@[simp] theorem loc_right (j : Edge d) (l : Size d) (i : SitesOf l) :
    loc (right j) l i = Stats.B (net l) (line j l i) :=
  Reply.project_node (PL.cover_shift l i) j true

theorem line_aligned (j : Edge d) (l : Size d) : Aligned (line j l) := by
  constructor
  · intro i k h
    apply loc_inj (left j) l
    rw [loc_left,loc_left]
    exact Prod.ext rfl h
  · intro i k h
    apply loc_inj (right j) l
    rw [loc_right,loc_right]
    exact Prod.ext rfl h

theorem eventually_loc (a c : Idx d) :
    ∀ᶠ l in volumes d, ∀ i : SitesOf l, loc a l i = loc c l i ↔ a = c := by
  let R := fun a : Idx d => ∑ j, |(a.2 j:ℝ)|
  have z (a : Idx d) : Boxed (R a) a.2 :=
    fun j => single_le_sum (f := fun j => |(a.2 j:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j)
  filter_upwards [eventually_wide d (max (R a) (R c))] with l h
  intro i
  refine ⟨fun u => Prod.ext (congrArg (Prod.fst (α:=Bool) (β:=SitesOf l)) u) ?_,fun g => g ▸ rfl⟩
  exact h.inj ((z a).mono (le_max_left _ _)) ((z c).mono (le_max_right _ _))
    (add_right_cancel (congrArg Prod.snd u : reduce l a.2+i = reduce l c.2+i))

@[simp] theorem lr (j : Edge d) : left j ≠ right j := ab _ _
theorem mates_iff : a ∈ mates j ↔ a = left j ∨ a = right j := by
  change a ∈ ({left j,right j} : Finset _) ↔ _
  simp

theorem spare_loc (h : a ∉ mates j) :
    ∀ᶠ l in volumes d, ∀ i, loc a l i ∉ dual (net l) (line j l i) := by
  filter_upwards [eventually_loc a (left j),eventually_loc a (right j)] with l p q
  intro i
  simp only [dual,mem_insert,mem_singleton,← loc_left,← loc_right,p i,q i]
  exact mt mates_iff.mpr h

theorem few_loc (a : Idx d) (e : Wire l) :
    ∃ s : Finset (SitesOf l), s.card ≤ 2 ∧ ∀ i, i ∉ s → loc a l i ∉ dual (net l) e := by
  obtain ⟨s,p,h⟩ := inject_single (loc_inj a l) (Stats.A (net l) e)
  obtain ⟨u,q,k⟩ := inject_single (loc_inj a l) (Stats.B (net l) e)
  refine ⟨s ∪ u,(card_union_le _ _).trans (Nat.add_le_add p q),?_⟩
  intro i hi
  simp only [dual,mem_insert,mem_singleton,not_or]
  exact ⟨h i (fun r => hi (mem_union_left _ r)),k i (fun r => hi (mem_union_right _ r))⟩

end PureHeat.Charges
