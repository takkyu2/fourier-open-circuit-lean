module

public import Heat.Relate

/-! Extending a product by its two reserved factors. -/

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

theorem Away.noLeft (r : Away J j) : left j ∉ J :=
  fun h => r _ h (mates_iff.mpr (Or.inl rfl))
theorem Away.noRight (r : Away J j) : right j ∉ J :=
  fun h => r _ h (mates_iff.mpr (Or.inr rfl))

theorem attach_letter (R : Weights d) (φ : Alphabet d) (h : a ∉ J) (v : Letter) :
    script R (insert a J) (Function.update φ a v) =
      fun l i x => script R J φ l i x * jot a v l i x := by
  rw [script_insert _ _ h,Function.update_self]
  funext l i x
  unfold script
  have g (b) (hb : b ∈ J) : Function.update φ a v b = φ b :=
    Function.update_of_ne (fun k : b = a => h (k ▸ hb)) _ _
  exact congrArg (fun q => R l i x.1 * q * jot a v l i x)
    (prod_congr rfl (fun b hb => by rw [g b hb]))

theorem two_word (R : Weights d) (r : Away J j) (φ : Alphabet d) (v w : Letter) :
    coupled R J φ j (duplex v w) =
    word R (insert (right j) (insert (left j) J))
      (Function.update (Function.update φ (left j) v) (right j) w) := by
  have k : right j ∉ insert (left j) J := by
    simp [r.noRight,(lr j).symm]
  rw [word,attach_letter _ _ k]
  simp only [attach_letter R φ r.noLeft]
  funext l x
  simp only [coupled,transfer,attach,marked,total,totalOf]
  apply sum_congr rfl
  intro i _
  rw [jot,jot,loc_left,loc_right,mul_assoc]
  rfl

theorem Invariant.duplex (h : Invariant T X) (M : ℝ) (r : Away J j)
    (φ : Alphabet d) (v w : Letter) : Movable T X M J φ j (Charges.duplex v w) := by
  intro R m t
  rw [two_word _ r]
  exact h.unread m _ _ _

theorem Invariant.trade (h : Invariant T X) (w : Minor M R) (r : Away J j)
    (φ : Alphabet d) (v y : Letter) :
    Same T X (coupled R J φ j (Charges.duplex v y)) (coupled R J φ j (Charges.duplex y v)) := by
  have a := (duplex_probe v y).exchange (duplex_cont _ _)
  have m : (fun p => Charges.duplex v y p.swap) = Charges.duplex y v :=
    funext fun _ => mul_comm _ _
  rw [m] at a
  exact (h.relate w r (duplex_probe y v) (duplex_probe v y) a (h.duplex _ r φ _ _)
    (h.duplex _ r φ _ _)).symm

end PureHeat.Charges
