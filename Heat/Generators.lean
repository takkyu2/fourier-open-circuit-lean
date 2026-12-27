module

public import Heat.OneRepresentative

/-! Static or energy representatives for the full linear span of generators. -/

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

theorem tapeTest.represent (y : tapeTest Y) (ht : 0 < T) :
    Representative T 𝒜 Y := by
  obtain ⟨W,b,B,C,K,rfl,p,q,g,u⟩ := y
  refine Representative.zero ⟨u.mono fun _ m => m.1.square ht,_,g,u.mono fun _ m => m.2⟩ ?_
  intro X h
  have z := h.erase (D:=W) (b:=b) p q (u.mono fun _ m => m.1) 0
  have e : read 0 (total W) = total W := by funext l x;rw [read,slide_self h.dim]
  exact (Same.ae ht (Y:=total W) (Z:=read 0 (total W))
    (Eventually.of_forall fun _ _ _ => by rw [e])).out z

theorem gen_rep (hd : dimensions d) (ht : 0 < T) (k : Y ∈ testSet T 𝒜) :
    Representative T 𝒜 Y := by
  rcases k with rfl|⟨u,p,q,b⟩|y|⟨M,R,J,φ,a,c,rfl,m,g,v,e,i,j⟩|z
  · exact ⟨(Untaped.mass T d).test (mass_bounded ht d).sq,_,mass_mem _ _,
      mass_bounded ht d,fun _ _ => Same.refl _ _ _⟩
  · exact ⟨p.untaped.test b.sq,period Y,Submodule.subset_span (Set.mem_insert_of_mem _
      ⟨Y,⟨u,p,q,b⟩,rfl⟩),b.period ht,fun _ h => (h.environment b p).symm⟩
  · exact y.represent ht
  · exact Representative.zero ((Untaped.word R J φ).test (m.l2 ht J φ)) (fun _ h =>
      h.product_zero m g i v j e)
  · exact z.represent hd ht

theorem span_rep (hd : dimensions d) (ht : 0 < T) (p : Y ∈ testSpan T 𝒜) :
    Representative T 𝒜 Y := by
  unfold testSpan at p
  induction p using Submodule.span_induction with
  | mem z h => exact gen_rep hd ht h
  | zero =>
    have k : Untaped (0 : Family d) := fun _ _ _ _ _ => rfl
    exact Representative.zero (k.test (inL2_zero T d)) (fun _ _ => invisible_zero _ _)
  | add _ _ _ _ a b => exact a.plus b
  | smul s _ _ a => exact a.scale s

end PureHeat.Charges
