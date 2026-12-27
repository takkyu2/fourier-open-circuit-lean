module

public import Heat.Connected

/-! Distinct unused momentum sites of the opposite species. -/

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

theorem many (hd : dimensions d) (a : Idx d) (J : Finset (Idx d)) (N : ℕ) :
    ∃ ρ : Fin N → Idx d, Function.Injective ρ ∧ ∀ n, ρ n ∉ J ∧ (ρ n).1 ≠ a.1 := by
  let f : ℤ → Idx d := fun n => (!a.1,fun _ => n)
  have p : Function.Injective f := fun _ _ e =>
    congrArg (fun x : Idx d => x.2 (direction hd).some) e
  let s := Set.range f \ (J : Set (Idx d))
  have g : s.Infinite := (Set.infinite_range_of_injective p).sdiff J.finite_toSet
  let r := Set.Infinite.natEmbedding s g
  refine ⟨fun n => (r n).1,?_,fun n => ⟨(r n).2.2,?_⟩⟩
  · intro n m e
    exact Fin.ext (r.injective (Subtype.ext e))
  · obtain ⟨v,hv⟩ := (r n).2.1
    change (r n).1.1 ≠ a.1
    rw [← hv]
    simp [f]

def placed (l : Size d) (i : SitesOf l) (a : Idx d) := loc a l i
def supportAt (J : Finset (Idx d)) (l : Size d) (i : SitesOf l) :=
  J.image (placed l i)

theorem eventually_distinct (J : Finset (Idx d)) :
    ∀ᶠ l in volumes d, ∀ i, Set.InjOn (placed l i) (J : Set (Idx d)) := by
  have p : ∀ᶠ l in volumes d, ∀ a ∈ J, ∀ c ∈ J, ∀ i,
      loc a l i = loc c l i ↔ a = c :=
    (eventually_all_finset J).mpr fun a _ => (eventually_all_finset J).mpr fun c _ =>
      eventually_loc a c
  filter_upwards [p] with l h
  exact fun i a ha c hc e => (h a ha c hc i).mp e

theorem eventually_embed (p : Function.Injective ρ) :
    ∀ᶠ l in volumes d, ∀ i, Function.Injective (placed l i ∘ ρ) := by
  filter_upwards [eventually_distinct (univ.image ρ)] with l h
  intro i n m e
  exact p (h i (mem_image_of_mem _ (mem_univ n)) (mem_image_of_mem _ (mem_univ m)) e)


theorem few_meets (J : Finset (Idx d)) (p : Port (SitesOf l)) :
    ∃ s : Finset (SitesOf l), s.card ≤ J.card ∧
      ∀ i, p ∈ supportAt J l i → i ∈ s := by
  refine ⟨J.image (fun b => p.2 - reduce l b.2),card_image_le,?_⟩
  intro i h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  refine mem_image.mpr ⟨b,hb,?_⟩
  change reduce l b.2 + i - reduce l b.2 = i
  abel

theorem both_meets (a : Idx d) (J : Finset (Idx d)) (p : ∀ n, (ρ n).1 ≠ a.1)
    (r : ∀ i, Function.Injective (placed l i ∘ ρ)) (k : Fin N × SitesOf l) :
    ∃ s : Finset (Fin N × SitesOf l), s.card ≤ J.card*(J.card+1) ∧
      ∀ j, loc a l k.2 ∈ supportAt (insert (ρ j.1) J) l j.2 →
        loc (ρ j.1) l j.2 ∈ supportAt (insert (ρ k.1) J) l k.2 → j ∈ s := by
  obtain ⟨B,hB,b⟩ := few_meets J (loc a l k.2)
  let W := supportAt (insert (ρ k.1) J) l k.2
  let A := fun i => univ.filter fun n => loc (ρ n) l i ∈ W
  let L := fun i => (A i).image (fun n => (n,i))
  have m (i) : (L i).card ≤ J.card+1 := by
    refine card_image_le.trans ?_
    refine (card_le_card_of_injOn (placed l i ∘ ρ) (t:=W)
      (fun n hn => (mem_filter.mp hn).2) (r i).injOn).trans ?_
    exact card_image_le.trans (card_insert_le _ _)
  refine ⟨B.biUnion L,card_biUnion_le.trans ?_,?_⟩
  · refine (sum_le_sum (fun i _ => m i)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hB
  · intro j g h
    have v : loc a l k.2 ≠ placed l j.2 (ρ j.1) :=
      fun e => p j.1 (congrArg (Prod.fst (β:=SitesOf l)) e.symm)
    rw [supportAt,image_insert,mem_insert] at g
    exact mem_biUnion.mpr ⟨j.2,b _ (g.resolve_left v),
      mem_image.mpr ⟨j.1,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩

end PureHeat.Charges
