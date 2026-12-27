module

public import Heat.PairFrame
public import Heat.LinkMean

/-! Translate sums with bounded incidence and a pair reserved for resampling. -/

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

/-- The only momentum coordinates allowed to vary are the two on e. -/
def edit (e : Wire l) (x y : Gas l) :=
  ∀ j, j ∉ dual (net l) e → value j x = value j y

def ignores (e : Wire l) (F : Box l → ℝ) :=
  ∀ z x y, edit e x y → F (z,x) = F (z,y)

structure Spare (E : ColumnAt l) (M : ℝ) (n : ℕ) (W : Window l) : Prop where
  nn : 0 ≤ M
  meas : ∀ i, Measurable (W i)
  size : ∀ i x, safe x.2 → |W i x| ≤ M
  own : ∀ i, ignores (E i) (W i)
  rest : ∀ e, ∃ s : Finset (SitesOf l), s.card ≤ n ∧ ∀ i, i ∉ s → ignores e (W i)

theorem Spare.shield (h : Spare E M n W) (b : Bool) : Shield b E M n W := by
  have v (e : Wire l) (x : Gas l) (q : ℝ) : edit e (put b e x q) x := by
    intro j _
    unfold value;rw [put_first]
  refine ⟨h.nn,h.meas,h.size,fun i z x q => h.own i z _ _ (v _ x q),?_⟩
  intro z f
  obtain ⟨s,g,k⟩ := h.rest f
  exact ⟨s,g,fun i hi x q => k i hi z _ _ (v _ x q)⟩

theorem Spare.mul (h : Spare E M n W) (k : Spare E B m V) :
    Spare E (M*B) (n+m) (fun i x => W i x * V i x) := by
  have o := (h.shield true).mul (k.shield true)
  refine ⟨o.nn,o.meas,o.size,?_,?_⟩
  · intro i z x y r;dsimp only;rw [h.own i z x y r,k.own i z x y r]
  · intro f
    obtain ⟨s,hs,a⟩ := h.rest f
    obtain ⟨t,ht,b⟩ := k.rest f
    refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add hs ht),?_⟩
    intro i hi z x y r
    dsimp only
    rw [a i (fun p => hi (mem_union_left _ p)) z x y r,
      b i (fun p => hi (mem_union_right _ p)) z x y r]

end PureHeat.Charges
