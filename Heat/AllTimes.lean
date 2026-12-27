module

public import Heat.Stencil

/-! Environment-weighted products can be read at any fixed time in the invariant pairing. -/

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

def nearby (a : Idx d) : Finset (Edge d) :=
  univ.image (fun v : Fin d × Bool => wire (axes d) a.1 a.2 v.1 v.2)

def touching (J : Finset (Idx d)) := J.biUnion nearby

theorem near_node (j : Edge d) (p : Bool) : j ∈ nearby (node (wiring (axes d)) j p) := by
  apply mem_image.mpr
  rw [node_eq]
  exact ⟨j.2,mem_univ _,wire_end _ _ _⟩

theorem part_final (hd : dimensions d) (p : t ≤ u) (q : u ≤ t+step) (h : a ∈ J)
    (v : Letter) (i : SitesOf l) (x : Box l) :
    part t u (touching J) a v l i x = jot a v l i (slide t u x) := by
  unfold part chooseBy
  split
  · rfl
  next g =>
    let b := PL.recenter l i
    have z : idle (wiring (axes d)) (active (phase d (x.1.1.1 ∘ b)) t u) a := by
      rintro j hj r rfl
      exact g ⟨j,mem_biUnion.mpr ⟨_,h,near_node j r⟩,node_dual _ _ _,hj⟩
    have f : idle (net l) (hits x.1 t u) (loc a l i) :=
      (PL.cover_shift l i).off (a:=x.1.1.1) a.1 a.2 z
    unfold jot slide path mesh
    simp only [(x.1.1.2.spacing hd).run p q]
    exact congrArg v.eval (idle_value f x.2).symm

theorem Invariant.traverse (h : Invariant T X) (w : Minor M R)
    (J : Finset (Idx d)) (φ : Alphabet d) (t u : ℝ) :
    Same T X (read t (word R J φ)) (read u (word R J φ)) := by
  have forward (s v : ℝ) (r : s ≤ v) :
      Same T X (read s (word R J φ)) (read v (word R J φ)) := by
    refine byIntervals (fun r q =>
      Same T X (read r (word R J φ)) (read q (word R J φ))) ?_
        (fun _ _ _ _ _ x y => x.trans y) r
    intro t u p q
    refine (h.stencil w p q J φ (touching J)).trans (Same.ae h.temp ?_)
    refine Eventually.of_forall fun l x _ => ?_
    have e : mixed t u (touching J) R J φ l =
        fun i x => script R J φ l i (slide t u x) := by
      funext i x
      exact congrArg (R l i x.1 * ·)
        (prod_congr rfl (fun a ha => part_final h.dim p q ha (φ a) i x))
    simp only [read,total,word,totalOf,e,slide_via h.dim]
  rcases le_total t u with v|v
  · exact forward _ _ v
  · exact (forward _ _ v).symm

theorem Invariant.unread (h : Invariant T X) (w : Minor M R)
    (J : Finset (Idx d)) (φ : Alphabet d) (t : ℝ) :
    Same T X (read t (word R J φ)) (word R J φ) := by
  have e : read 0 (word R J φ) = word R J φ := by
    funext l x;rw [read,slide_self h.dim]
  simpa only [e] using h.traverse w J φ t 0

end PureHeat.Charges
