module

public import Heat.RemoveTape
public import Heat.UniformReading

/-! Realizing centered products on the full-measure regular sets. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {D H : Panel d} {P Q : Finset (Idx d)} {U : Finset (Tape d)}
  {a c : Idx d} {R S : Weights d} {φ : Alphabet d} {b : Bool} {e : Wire l}

namespace Term

theorem assemble (p : Term d) (ht : 0 < T) (J : Finset (Sites d)) (P : Finset (Idx d))
    (U : Finset (Tape d)) : Assembled T 𝒜 (p.term J P U) := by
  induction U using Finset.induction_on with
  | empty =>
    have e : p.term J P ∅ = script (p.env J) P p.letters := by
      funext l i x; simp [term]
    rw [e]; exact p.momentum_assembled ht _ _
  | @insert a U ha ih =>
    have m : Assembled T 𝒜 (p.remove J P U a) := by
      refine tape_assembled (K:=p.slopes (insert a U) + |p.offset a| * p.slopes U)
        ht (by norm_num) (add_nonneg (p.slopes_nn _)
          (mul_nonneg (abs_nonneg _) (p.slopes_nn _)))
        (fun _ => p.remove_meas _ _ _ _) ?_ (p.remove_residue J P ha)
      intro l
      rw [remove,total_minus,total_scale]
      exact tame_difference (p.tame _ _ _ _) (p.tame _ _ _ _) _
    simpa only [remove,sub_add_cancel] using m.plus (ih.scale (p.offset a))

end Term

def Realized (T : ℝ) (𝒜 : Set (Family d)) (X : Family d) :=
  ∃ Y ∈ testSpan T 𝒜, ∀ᶠ l in volumes d, ∀ x, safe x.2 → X l x = Y l x

theorem Realized.plus (p : Realized T 𝒜 X) (q : Realized T 𝒜 Y) : Realized T 𝒜 (X+Y) := by
  obtain ⟨E,m,h⟩ := p
  obtain ⟨F,n,k⟩ := q
  refine ⟨E+F,Submodule.add_mem _ m n,?_⟩
  filter_upwards [h,k] with l a b
  exact fun x hx => congrArg₂ (· + ·) (a x hx) (b x hx)

theorem Realized.scale (p : Realized T 𝒜 X) (c : ℝ) : Realized T 𝒜 (c • X) := by
  obtain ⟨E,m,h⟩ := p
  refine ⟨c • E,Submodule.smul_mem _ _ m,?_⟩
  filter_upwards [h] with l a
  exact fun x hx => congrArg (c * ·) (a x hx)

end PureHeat.Charges
