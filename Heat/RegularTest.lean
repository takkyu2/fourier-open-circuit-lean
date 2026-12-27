module

public import Heat.ClosureFixed

/-! Approximability in the seed variables and linearity of the test class. -/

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

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {v w : Letter} {f g : ℝ → ℝ}

def RegularTest (T : ℝ) (Y : Family d) :=
  InL2 T Y ∧ ∃ K, 0 ≤ K ∧ ∀ᶠ l in volumes d, Tame K (Y l)

theorem Untaped.test (p : Untaped Y) (a : InL2 T Y) : RegularTest T Y :=
  ⟨a,0,le_rfl,Eventually.of_forall p.tame⟩

theorem RegularTest.plus (p : RegularTest T Y) (q : RegularTest T Z) :
    RegularTest T (Y+Z) := by
  obtain ⟨a,C,c,k⟩ := p
  obtain ⟨f,D,e,g⟩ := q
  refine ⟨a.plus f,C+D,add_nonneg c e,?_⟩
  filter_upwards [k,g] with l r t
  intro z b i x y h hxy
  have m := (abs_add_le _ _).trans
    (add_le_add (r z b i x y h hxy) (t z b i x y h hxy))
  rw [← add_mul] at m
  simp only [Pi.add_apply,fiber]
  rw [add_sub_add_comm]
  exact m

theorem RegularTest.scale (p : RegularTest T Y) (s : ℝ) :
    RegularTest T (s • Y) := by
  obtain ⟨a,C,c,k⟩ := p
  refine ⟨a.mul s,|s| * C,mul_nonneg (abs_nonneg _) c,?_⟩
  filter_upwards [k] with l r
  intro z b i x y h hxy
  simp only [fiber,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (r z b i x y h hxy) (abs_nonneg _)

theorem near_regular {S : Set (Family d)} (w : Near T X S)
    (p : ∀ Y ∈ S, RegularTest T Y) : Approx T X := by
  intro δ h
  obtain ⟨Y,b,y⟩ := w δ h
  obtain ⟨f,K,k,q⟩ := p Y b
  refine ⟨K,k,?_⟩
  filter_upwards [y,f,q] with l m r t
  exact ⟨_,r,t,m⟩

theorem Stable.invariant (p : Stable Y) (q : Untaped Y) (b : Bounded T Y)
    (hd : dimensions d) (ht : 0 < T) : Invariant T Y := by
  refine ⟨hd,ht,b.sq,b.bound,?_,?_⟩
  · intro t
    simp only [p t,sub_self,sqV,ms,zero_pow (by norm_num : 2 ≠ 0),integral_zero,zero_div]
    exact tendsto_const_nhds
  · intro δ h
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [b.sq] with l a
    refine ⟨_,a,q.tame l,?_⟩
    simp [sqV,ms,h.le]

end PureHeat.Charges
