module

public import Heat.Permuted
public import Heat.Coordinates

/-! The transpositions on the actual collision graph connect all momentum offsets. -/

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

def Interchange (T : ℝ) (X : Family d) (a b : Idx d) :=
  EqualUnder T X (Equiv.swap a b)

theorem Interchange.self (T : ℝ) (X : Family d) (a : Idx d) : Interchange T X a a := by
  rw [Interchange,Equiv.swap_self]
  exact idle_perm T X

theorem Interchange.flip (r : Interchange T X a c) : Interchange T X c a := by
  rwa [Interchange,Equiv.swap_comm]

theorem Interchange.step {b : Idx d} (r : Interchange T X a b)
    (q : Interchange T X b c) : Interchange T X a c := by
  by_cases z : a = c
  · exact z ▸ Interchange.self T X a
  by_cases e : a = b
  · rwa [e]
  by_cases f : b = c
  · rwa [← f]
  have m : ((Equiv.swap a b).trans (Equiv.swap b c)).trans (Equiv.swap a b) =
      Equiv.swap a c := by
    apply Equiv.ext
    intro i
    by_cases h : i = a
    · rw [h];simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm z) (Ne.symm f)]
    by_cases g : i = b
    · rw [g];simp [Equiv.swap_apply_of_ne_of_ne e z,Equiv.swap_apply_of_ne_of_ne (Ne.symm e) f]
    by_cases k : i = c
    · rw [k];simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm z) (Ne.symm f)]
    · simp [Equiv.swap_apply_of_ne_of_ne h g,Equiv.swap_apply_of_ne_of_ne g k,
        Equiv.swap_apply_of_ne_of_ne h k]
  rw [Interchange,← m]
  exact (EqualUnder.compose r q).compose r

theorem direction (hd : dimensions d) : Nonempty (Fin d) := by
  rcases hd with rfl|rfl <;> exact ⟨0⟩

theorem Invariant.within (h : Invariant T X) (i : Sites d) :
    Interchange T X (false,i) (true,i) :=
  h.exchange (i,(direction h.dim).some,false)

theorem Invariant.neighbor (h : Invariant T X) (i : Sites d) (q : Fin d) :
    Interchange T X (false,i) (false,axes d q i) :=
  Interchange.step (b:=(true,axes d q i)) (h.exchange (i,q,true)) (h.within _).flip


theorem Invariant.from_origin (h : Invariant T X) (a : Idx d) :
    Interchange T X (false,0) a := by
  have reach (i : Sites d) : Interchange T X (false,0) (false,i) := by
    induction i using PL.Probe.steps with
    | z => exact Interchange.self _ _ _
    | u i j ih => exact ih.step (h.neighbor i j)
    | v i j ih =>
      have f := h.neighbor ((axes d j).symm i) j
      rw [Equiv.apply_symm_apply] at f
      exact ih.step f.flip
  rcases a with ⟨p,i⟩
  cases p
  · exact reach i
  · exact (reach i).step (h.within i)

theorem Invariant.interchange (h : Invariant T X) (a c : Idx d) : Interchange T X a c :=
  (h.from_origin a).flip.step (h.from_origin c)

def pointed (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) (a : Idx d) (v : Letter) :=
  word R (insert a J) (Function.update φ a v)

theorem Invariant.move (h : Invariant T X) (w : Minor M R) (φ : Alphabet d) (v : Letter)
    (p : a ∉ J) (q : c ∉ J) :
    Same T X (pointed R J φ a v) (pointed R J φ c v) := by
  refine (h.interchange a c M R w (insert a J) (Function.update φ a v)).trans ?_
  apply Same.ae h.temp
  refine Eventually.of_forall fun l x hx => ?_
  rw [pointed,word,attach_letter R φ q]
  simp only [permuted,total,totalOf,prod_insert p,Function.update_self,Equiv.swap_apply_left,
    script]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (jot c v _ _ _),← mul_assoc]
  congr 2
  refine prod_congr rfl fun b hb => ?_
  have e : b ≠ a := fun r => p (r ▸ hb)
  have f : b ≠ c := fun r => q (r ▸ hb)
  rw [Equiv.swap_apply_of_ne_of_ne e f,Function.update_of_ne e]

end PureHeat.Charges
