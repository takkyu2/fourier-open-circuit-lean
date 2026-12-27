module

public import Heat.Generators

/-! Each static plus energy representative is exactly invariant at every volume. -/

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

theorem stationary_of_mem (ht : 0 < T) (p : Y ∈ stationarySpan T 𝒜) :
    Frozen Y ∧ Bounded T Y := by
  unfold stationarySpan at p
  induction p using Submodule.span_induction with
  | mem z k =>
    obtain ⟨Y,⟨_,a,b,c⟩,rfl⟩ := k
    exact ⟨a.period_static b,c.period ht⟩
  | zero =>
    exact ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,bounded_zero _ _⟩
  | add X Y _ _ a b =>
    refine ⟨⟨?_,?_⟩,a.2.add b.2⟩
    · intro l z x y;exact congrArg₂ (· + ·) (a.1.1 l z x y) (b.1.1 l z x y)
    · intro l t z x;exact congrArg₂ (· + ·) (a.1.2 l t z x) (b.1.2 l t z x)
  | smul r X _ a =>
    exact ⟨⟨fun l z x y => congrArg (r * ·) (a.1.1 l z x y),
      fun l t z x => congrArg (r * ·) (a.1.2 l t z x)⟩,a.2.scale r⟩

theorem physical_unpack (p : Y ∈ physicalSpan T 𝒜) :
    ∃ U ∈ stationarySpan T 𝒜, ∃ c : ℝ, Y = U + c • mass T d := by
  unfold physicalSpan at p
  induction p using Submodule.span_induction with
  | mem z k =>
    rcases k with h|h
    · exact ⟨0,Submodule.zero_mem _,1,by simpa using h⟩
    · exact ⟨_,Submodule.subset_span h,0,by simp⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,by simp⟩
  | add X Y _ _ a b =>
    obtain ⟨U,p,r,rfl⟩ := a
    obtain ⟨V,q,s,rfl⟩ := b
    exact ⟨_,Submodule.add_mem _ p q,r+s,by rw [add_smul,add_add_add_comm]⟩
  | smul r X _ a =>
    obtain ⟨U,p,s,rfl⟩ := a
    exact ⟨_,Submodule.smul_mem _ r p,r*s,by rw [smul_add,smul_smul]⟩

theorem static_sub (T : ℝ) (𝒜 : Set (Family d)) :
    stationarySpan T 𝒜 ≤ physicalSpan T 𝒜 :=
  Submodule.span_mono (Set.subset_insert _ _)

theorem physical_invariant (hd : dimensions d) (ht : 0 < T) (p : Y ∈ physicalSpan T 𝒜) :
    Invariant T Y ∧ Stable Y := by
  obtain ⟨U,k,c,rfl⟩ := physical_unpack p
  obtain ⟨q,b⟩ := stationary_of_mem ht k
  have r : Stable (U+c • mass T d) := by
    intro t
    change shift t U+c • shift t (mass T d) = _
    rw [q.stable t,mass_fixed hd]
  have e : Untaped (U+c • mass T d) := by
    intro l z x y h
    exact congrArg₂ (·+·) (q.1 l z x y) (congrArg (c * ·) (Untaped.mass T d l z x y h))
  exact ⟨r.invariant e (b.add ((mass_bounded ht d).scale c)) hd ht,r⟩

end PureHeat.Charges
