module

public import Heat.RegularTest

/-! The algebraic local test span and its static and energy representatives. -/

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

variable {𝒜 : Set (Family d)}

/- `Charges.envBasis` is defined in Heat.Specification.
Any chosen square-integrable test family in the angle and static-label sector. -/

def physicalSpan (T : ℝ) (A : Set (Family d)) :=
  Submodule.span ℝ (insert (mass T d) (period '' envBasis T A))

def tapeTest (Y : Family d) :=
  ∃ W : Panel d, ∃ b B C K, Y = total W ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ K ∧
    ∀ᶠ l in volumes d, Reject b B C (W l) ∧ Tame K (Y l)

def mixedTest (T : ℝ) (Y : Family d) :=
  ∃ M R J φ a c, Y = word R J φ ∧ Minor M R ∧ a ∈ J ∧ c ∈ J ∧ a ≠ c ∧
    Centered T (φ a) ∧ Centered T (φ c)

def oneTest (T : ℝ) (Y : Family d) :=
  ∃ M R s a, Y = lone R T s a ∧ Minor M R ∧ 0 < s ∧
    ((∃ F, timeWeight R = rooted F) ∨ (∃ n, ∀ᶠ l in volumes d, LabelTest n R l))

/-- Linear span before taking the fluctuation seminorm closure. -/
def testSet (T : ℝ) (A : Set (Family d)) : Set (Family d) :=
  {Y | Y = mass T d ∨ Y ∈ envBasis T A ∨ tapeTest Y ∨ mixedTest T Y ∨ oneTest T Y}

def testSpan (T : ℝ) (A : Set (Family d)) := Submodule.span ℝ (testSet T A)

def Representative (T : ℝ) (𝒜 : Set (Family d)) (Y : Family d) :=
  RegularTest T Y ∧ ∃ V ∈ physicalSpan T 𝒜, Bounded T V ∧
    ∀ X, Invariant T X → Same T X Y V

theorem Representative.plus (p : Representative T 𝒜 Y) (q : Representative T 𝒜 Z) :
    Representative T 𝒜 (Y+Z) := by
  obtain ⟨a,U,m,u,r⟩ := p
  obtain ⟨b,V,n,v,t⟩ := q
  exact ⟨a.plus b,U+V,Submodule.add_mem _ m n,u.add v,
    fun X h => (r X h).plus (t X h) h.square a.1 u.sq b.1 v.sq⟩

theorem Representative.scale (p : Representative T 𝒜 Y) (s : ℝ) :
    Representative T 𝒜 (s • Y) := by
  obtain ⟨a,U,m,u,r⟩ := p
  exact ⟨a.scale s,s • U,Submodule.smul_mem _ _ m,u.scale s,fun X h => (r X h).mul s⟩

theorem Representative.zero (a : RegularTest T Y)
    (p : ∀ X, Invariant T X → Invisible T X Y) :
    Representative T 𝒜 Y := by
  refine ⟨a,0,Submodule.zero_mem _,bounded_zero _ _,fun X h => ?_⟩
  apply Same.of_minus _ h.square a.1 (inL2_zero _ _)
  rw [sub_zero];exact p _ h

end PureHeat.Charges
