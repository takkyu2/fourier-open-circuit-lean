module

public import Heat.Pieces

/-! Extracting both factors at one edge, with constants for absent factors. -/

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

def choiceAt (J : Finset (Idx d)) (φ : Alphabet d) (a : Idx d) : Letter :=
  if a ∈ J then φ a else blank

def duplex (v w : Letter) (p : Pair) := v p.1 * w p.2

theorem duplex_cont (v w : Letter) : Continuous (duplex v w) :=
  (v.cont.comp continuous_fst).mul (w.cont.comp continuous_snd)

theorem duplex_probe (v w : Letter) : Probe 1 (duplex v w) := by
  refine ⟨zero_le_one,(duplex_cont v w).measurable,fun p hp => ?_⟩
  rw [duplex,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (w.small _ hp.2.1)).trans (v.small _ hp.1)

def testAt (J : Finset (Idx d)) (φ : Alphabet d) (j : Edge d) :=
  duplex (choiceAt J φ (left j)) (choiceAt J φ (right j))

theorem split_prod (J : Finset (Idx d)) (j : Edge d) (f : Idx d → ℝ) :
    ∏ a ∈ J, f a = (∏ a ∈ J \ mates j, f a) *
      ((if left j ∈ J then f (left j) else 1) * (if right j ∈ J then f (right j) else 1)) := by
  let L := (mates j).filter (· ∈ J)
  have p : L ⊆ J := fun _ h => (mem_filter.mp h).2
  have e : J \ L = J \ mates j := by
    ext a
    simp only [Finset.mem_sdiff,L,Finset.mem_filter]
    tauto
  have g := prod_sdiff (f:=f) p
  rw [e] at g
  have b : mates j = {left j,right j} := by ext;simp [mates_iff]
  unfold L at g
  rw [prod_filter,b,prod_insert (by simp),prod_singleton] at g
  exact g.symm

theorem in_place (i : SitesOf l) (x : Box l)
    (J : Finset (Idx d)) (φ : Alphabet d) (j : Edge d) :
    testAt J φ j (look (line j l i) x.2).1 =
      ((if left j ∈ J then jot (left j) (φ (left j)) l i x else 1) *
       (if right j ∈ J then jot (right j) (φ (right j)) l i x else 1)) := by
  by_cases r : left j ∈ J <;> by_cases s : right j ∈ J <;>
    simp only [testAt,duplex,choiceAt,jot,loc_left,loc_right,r,s,ite_true,ite_false] <;> rfl

end PureHeat.Charges
