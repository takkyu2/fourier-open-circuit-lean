module

public import Heat.TwoFactors

/-! Restriction to the active translates and extraction of their pair test. -/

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

def masked (t u : ℝ) (U : Finset (Edge d)) (R : Weights d)
    (J : Finset (Idx d)) (φ : Alphabet d) (j : Edge d) :=
  mixed t u U (sector R j t u) (J \ mates j) φ

theorem mask_frame (w : Minor M R) (hd : dimensions d) (p : t ≤ u) (q : u ≤ t+step)
    (U : Finset (Edge d)) (J : Finset (Idx d)) (φ : Alphabet d) (j : Edge d) :
    ∀ᶠ l in volumes d, Frame t u (line j l) M (4*(J \ mates j).card) (masked t u U R J φ j l) := by
  filter_upwards [(w.sector j t u).mix_both hd p q U
    (J:=J \ mates j) (j:=j) (fun _ h => (Finset.mem_sdiff.mp h).2) φ] with l h
  refine ⟨p,q,(line_aligned j l).inj,h.1,h.2,?_⟩
  intro i x v
  simp [masked,mixed,sector,v]

theorem extract_two (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d)
    {U' : Finset (Edge d)} (x y : Box l) (h : line j l i ∈ hits x.1 t u)
    (p : ∀ a ∈ mates j, part t u U' a (φ a) l i x = jot a (φ a) l i y)
    (q : ∀ a, a ∉ mates j → part t u U' a (φ a) l i x = part t u U a (φ a) l i x) :
    mixed t u U' R J φ l i x =
      masked t u U R J φ j l i x * testAt J φ j (look (line j l i) y.2).1 := by
  have k : (∏ a ∈ J \ mates j, part t u U' a (φ a) l i x) =
      ∏ a ∈ J \ mates j, part t u U a (φ a) l i x :=
    prod_congr rfl fun a ha => q a (Finset.mem_sdiff.mp ha).2
  rw [mixed,split_prod J j,k, p (left j) (by simp [mates_iff]),
    p (right j) (by simp [mates_iff]),masked,mixed,sector,ite_eq_left h,in_place,mul_assoc]


theorem mix_gap (hd : dimensions d) (q : u ≤ t+step) (h : j ∉ U) (R : Weights d)
    (J : Finset (Idx d)) (φ : Alphabet d) (i : SitesOf l) (x : Box l) :
    mixed t u U R J φ l i x - mixed t u (insert j U) R J φ l i x =
      masked t u U R J φ j l i x * testAt J φ j (look (line j l i) x.2).1 -
      masked t u U R J φ j l i x * testAt J φ j (look (line j l i) (slide t u x).2).1 := by
  by_cases p : line j l i ∈ hits x.1 t u
  · have a := extract_two (U:=U) (U':=U) R J φ x x p (fun a r =>
      ite_eq_right (not_selected hd q h p r)) (fun _ _ => rfl)
    have b := extract_two (U:=U) (U':=insert j U) R J φ x (slide t u x) p
      (fun a r => ite_eq_left (show selected t u (insert j U) a i x.1 from
        ⟨j,mem_insert_self _ _,r,p⟩)) (by
          intro a r
          simp only [part,chooseBy,select_insert,r,false_and,false_or])
    rw [a,b]
  · simp only [masked,mixed,sector,ite_false,zero_mul,part,chooseBy,select_insert,p,and_false,
      false_or,sub_self]

end PureHeat.Charges
