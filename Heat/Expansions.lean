module

public import Heat.TermValues

/-! A centered test and its conditional mean, stable under linear combinations. -/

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

/-- Expansion into a represented panel plus its environment-only summand. -/
def Assembled (T : ℝ) (𝒜 : Set (Family d)) (D : Panel d) :=
  ∃ E : Panel d, ∃ R : Weights d, total E ∈ testSpan T 𝒜 ∧
    (∀ᶠ l in volumes d, ∀ i z, Integrable (fiber (E l i) z) (law T l) ∧
      (∫ x, E l i (z,x) ∂law T l) = 0) ∧
    ∀ l i x, D l i x = E l i x + R l i x.1

theorem total_plus (D H : Panel d) : total (D+H) = total D + total H := by
  funext l x; simp [total,totalOf,sum_add_distrib]

theorem total_scale (c : ℝ) (D : Panel d) : total (c • D) = c • total D := by
  funext l x; simp [total,totalOf,mul_sum]

theorem Assembled.plus (p : Assembled T 𝒜 D) (q : Assembled T 𝒜 H) :
    Assembled T 𝒜 (D+H) := by
  obtain ⟨E,R,m,x,e⟩ := p
  obtain ⟨F,S,n,y,f⟩ := q
  refine ⟨E+F,R+S,by rw [total_plus];exact Submodule.add_mem _ m n,?_,?_⟩
  · filter_upwards [x,y] with l a b
    intro i z
    obtain ⟨u,v⟩ := a i z
    obtain ⟨r,s⟩ := b i z
    refine ⟨u.add r,?_⟩
    unfold fiber at u r
    simp only [Pi.add_apply,integral_add u r,v,s,add_zero]
  · intro l i w
    simp only [Pi.add_apply,e,f]
    ring

theorem Assembled.scale (p : Assembled T 𝒜 D) (c : ℝ) :
    Assembled T 𝒜 (c • D) := by
  obtain ⟨E,R,m,x,e⟩ := p
  refine ⟨c • E,c • R,by rw [total_scale];exact Submodule.smul_mem _ _ m,?_,?_⟩
  · filter_upwards [x] with l a
    intro i z
    obtain ⟨u,v⟩ := a i z
    refine ⟨u.const_mul c,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,v,mul_zero]
  · intro l i w
    simp only [Pi.smul_apply,smul_eq_mul,e,mul_add]

theorem Assembled.env (R : Weights d) :
    Assembled T 𝒜 (fun l i x => R l i x.1) := by
  refine ⟨0,R,?_,Eventually.of_forall (fun _ _ _ => ?_),?_⟩
  · rw [show total (0:Panel d) = 0 by funext l x; simp [total,totalOf]]
    exact Submodule.zero_mem _
  · constructor
    · exact integrable_zero _ _ _
    · simp
  · simp

end PureHeat.Charges
