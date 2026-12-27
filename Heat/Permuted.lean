module

public import Heat.Tangent

/-! Testing a finite product after relabeling momentum offsets. -/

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

abbrev Move (d : ℕ) := Equiv.Perm (Idx d)
def permuted (σ : Move d) (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) : Family d :=
  fun l x => ∑ i, R l i x.1 * ∏ a ∈ J, jot (σ a) (φ a) l i x
def EqualUnder (T : ℝ) (X : Family d) (σ : Move d) :=
  ∀ M R, Minor M R → ∀ J φ, Same T X (word R J φ) (permuted σ R J φ)

variable {σ τ : Move d}

theorem word_perm (σ : Move d) (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) :
    permuted σ R J φ = word R (J.image σ) (φ ∘ σ.symm) := by
  funext l x
  simp only [permuted,word,total,totalOf,script,prod_image σ.injective.injOn,
    Function.comp_apply,Equiv.symm_apply_apply]

theorem perm_perm (σ τ : Move d) (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) :
    permuted (σ.trans τ) R J φ = permuted τ R (J.image σ) (φ ∘ σ.symm) := by
  funext l x
  simp only [permuted,prod_image σ.injective.injOn,Function.comp_apply,Equiv.symm_apply_apply,
    Equiv.trans_apply]

theorem EqualUnder.compose (p : EqualUnder T X σ) (q : EqualUnder T X τ) :
    EqualUnder T X (σ.trans τ) := by
  intro M R w J φ
  refine (p M R w J φ).trans ?_
  rw [word_perm σ,perm_perm]
  exact q _ _ w _ _

theorem idle_perm (T : ℝ) (X : Family d) : EqualUnder T X (Equiv.refl _) :=
  fun _ _ _ _ _ => Same.refl _ _ _

theorem word_split (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) (j : Edge d) :
    word R J φ = coupled R (J \ mates j) φ j (testAt J φ j) := by
  funext l x
  simp only [word,script,transfer,coupled,total,attach,totalOf,marked]
  refine sum_congr rfl fun i _ => ?_
  rw [split_prod J j,in_place,mul_assoc]


theorem swap_word (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) (j : Edge d) :
    permuted (Equiv.swap (left j) (right j)) R J φ =
      coupled R (J \ mates j) φ j (duplex (choiceAt J φ (right j)) (choiceAt J φ (left j))) := by
  funext l x
  simp only [permuted,coupled,transfer,attach,totalOf,script,marked]
  refine sum_congr rfl fun i _ => ?_
  have e : (∏ a ∈ J \ mates j, jot (Equiv.swap (left j) (right j) a) (φ a) l i x) =
      ∏ a ∈ J \ mates j, jot a (φ a) l i x := by
    refine prod_congr rfl fun a ha => ?_
    have k := not_or.mp (mt mates_iff.mpr (Finset.mem_sdiff.mp ha).2)
    rw [Equiv.swap_apply_of_ne_of_ne k.1 k.2]
  rw [split_prod J j,e,Equiv.swap_apply_left,Equiv.swap_apply_right,mul_assoc]
  congr 2
  rw [mul_comm]
  by_cases p : left j ∈ J <;> by_cases q : right j ∈ J <;>
    simp only [duplex,choiceAt,jot,loc_left,loc_right,p,q,ite_true,ite_false] <;> rfl

theorem Invariant.exchange (h : Invariant T X) (j : Edge d) :
    EqualUnder T X (Equiv.swap (left j) (right j)) := by
  intro M R w J φ
  rw [word_split R J φ j,swap_word]
  exact h.trade w (fun _ ha => (Finset.mem_sdiff.mp ha).2) φ _ _

end PureHeat.Charges
