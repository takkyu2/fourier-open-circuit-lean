module

public import Heat.Rounds

/-! Reading arbitrary physical times and controlling the initial layers. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Classical

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {q : ℝ → Coeff X}
  {t u v : ℝ} {i : X} {p : Bool} {j l : Fin d} {k m n : ℤ}

theorem stamp_add (hd : dimensions d) (a : X → ℝ) (i : X) (k : ℤ) :
    stamp d a i k + (1/2:ℝ) ≤ stamp d a i (k+1) ∧ stamp d a i (k+1) ≤ stamp d a i k + 1 := by
  rcases hd with rfl|rfl <;> norm_num [stamp] <;> constructor <;> linarith

theorem floor_stamp (hd : dimensions d) (a : X → ℝ) (i : X) (u : ℝ) :
    ∃ k, stamp d a i k ≤ u ∧ u < stamp d a i (k+1) := by
  refine ⟨⌊(u-a i)*d⌋,?_⟩
  have l := Int.floor_le ((u-a i)*d)
  have r := Int.lt_floor_add_one ((u-a i)*d)
  rcases hd with rfl|rfl <;> norm_num only [stamp,Int.cast_add,Int.cast_one,Nat.cast_ofNat,Nat.cast_one] at l r ⊢ <;> constructor <;> linarith

theorem edge_window (hd : dimensions d) (ha : short b a) (hq : Solves b a t q)
    (i : X) (j l : Fin d) (m n : ℤ) (p : Bool)
    (hl : label l n = label j m + 1) (ht : t + 4 ≤ u)
    (hu : stamp d a (endAt b p (i,j,true)) (label j m) ≤ u)
    (hv : u < stamp d a (endAt b p (i,j,true)) (label l n)) :
    q u (p,endAt b p (i,j,true)) = localT d a q (label j m) (endAt b p (i,j,true)) ∨
    q u (p,endAt b p (i,j,true)) =
      (1/2:ℝ) * (localT d a q (label j m) i + localT d a q (label j m) (b j i)) := by
  rw [hl] at hv
  rcases lt_or_ge u (crossAt d a i (label j m)) with h|h
  · left; apply before_z hd ha hq i j m p _ hu h
    unfold step
    linarith [(stamp_add hd a (endAt b p (i,j,true)) (label j m)).2]
  · right; apply after_z hd ha hq i j l m n p hl _ h (by rwa [hl])
    linarith [(cross_diff hd ha i j p (label j m)).2.2]

def Adj (b : Moves X d) (i x : X) : Prop := x = i ∨ ∃ j, x = b j i ∨ x = (b j).symm i

theorem Adj.bound {f : X → ℝ} {L : ℝ} {x : X} (h : Adj b i x) (hl : 0 ≤ L)
    (hf : ∀ j y, |f (b j y) - f y| ≤ L) : |f x - f i| ≤ L := by
  rcases h with rfl|⟨j,rfl|rfl⟩
  · simpa
  · exact hf j i
  · rw [abs_sub_comm];simpa using hf j ((b j).symm i)

theorem window [NeZero d] (hd : dimensions d) (ha : short b a) (hq : Solves b a t q)
    (i : X) (p : Bool) (ht : t + 4 ≤ u) :
    ∃ (k : ℤ) (x : X), Adj b i x ∧ stamp d a i k ≤ u ∧ u < stamp d a i (k+1) ∧
      q u (p,i) = (1/2:ℝ) * (localT d a q k i + localT d a q k x) := by
  obtain ⟨k,f,g⟩ := floor_stamp hd a i u
  let j := axis d k
  let z := wire b p i j true
  have eq : endAt b p (z.1,j,true) = i := end_wire b p i j true
  have a₁ := edge_window hd ha hq z.1 j (axis d (k+1)) (turn d k) (turn d (k+1)) p
    (by simp [j]) ht (by rw [eq,show label j (turn d k) = k from label_axis k];exact f)
    (by rw [eq,label_axis];exact g)
  rw [eq,show label j (turn d k) = k from label_axis k] at a₁
  rcases a₁ with e|e
  · exact ⟨k,i,.inl rfl,f,g,by rw [e];ring⟩
  · cases p
    · exact ⟨k,b j i,.inr ⟨j,.inl rfl⟩,f,g,e⟩
    · refine ⟨k,(b j).symm i,.inr ⟨j,.inr rfl⟩,f,g,?_⟩
      rw [e]; simp [z,wire,add_comm]


theorem short.adj {x : X} (ha : short b a) (h : Adj b i x) : |a x - a i| ≤ 1/64 :=
  h.bound (by norm_num) fun j y => (ha j y).le

theorem short.stamp_adj (ha : short b a) {x : X} (h : Adj b i x) (k : ℤ) :
    |stamp d a x k - stamp d a i k| ≤ 1/64 := by
  simpa [stamp] using ha.adj h

theorem within (hd : dimensions d) (ha : short b a) {x : X} (h : Adj b i x)
    (hu : stamp d a i k ≤ u) (hv : u < stamp d a i (k+1)) :
    u - 2 ≤ stamp d a x k ∧ stamp d a x k ≤ u + 1 := by
  have := abs_le.mp (ha.stamp_adj h k)
  constructor <;> linarith [(stamp_add hd a i k).2]

theorem edge_adj (b : Moves X d) (e : Links X d) (p side : Bool) :
    Adj b (endAt b p e) (endAt b side e) := by
  rcases e with ⟨x,j,g⟩
  cases g
  · left; simp
  · cases p <;> cases side
    · exact .inl rfl
    · exact .inr ⟨j,.inl rfl⟩
    · exact .inr ⟨j,.inr (Equiv.symm_apply_apply (b j) x).symm⟩
    · exact .inl rfl

def Close (q : Coeff X) (f : X → ℝ) (δ : ℝ) := ∀ i, |q i - f i.2| ≤ δ
def Grad (b : Moves X d) (f : X → ℝ) (L : ℝ) := ∀ j i, |f (b j i) - f i| ≤ L

variable {f : X → ℝ} {δ L : ℝ}

theorem short_run (hq : Solves b a t q) (hl : 0 ≤ L) (hf : Grad b f L)
    (h : Close (q u) f δ) (ht : t ≤ u) (hu : u ≤ v) (hv : v ≤ u + step) :
    Close (q v) f (δ+L) := by
  intro i
  by_cases x : idle (wiring b) (active (phase d a) u v) i
  · rw [(hq _ _ ht hu hv).2 i x];exact (h i).trans (by linarith)
  unfold idle at x; push Not at x
  obtain ⟨e,he,p,rfl⟩ := x
  have g (side : Bool) : |q u (node (wiring b) e side) - f (node (wiring b) e p).2| ≤ δ+L :=
    le_trans (abs_sub_le _ (f (node (wiring b) e side).2) _)
      (add_le_add (h _) (by simp only [node_eq]; exact (edge_adj b e p side).bound hl hf))
  have ga : |q u (A (wiring b) e) - f (node (wiring b) e p).2| ≤ δ+L := g false
  have gb : |q u (B (wiring b) e) - f (node (wiring b) e p).2| ≤ δ+L := g true
  rw [(hq u v ht hu hv).1 e he]
  unfold Stats.average
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ga,abs_le.mp gb]

theorem initial_run (hq : Solves b a t q) (hl : 0 ≤ L) (hf : Grad b f L)
    (h : Close (q t) f δ) (n : ℕ) (ht : t ≤ u) (hu : u ≤ t+n*step) :
    Close (q u) f (δ+n*L) := by
  induction n generalizing u with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hu ⊢
    rwa [le_antisymm hu ht]
  | succ n ih =>
    push_cast at hu ⊢
    rw [add_mul,one_mul,← add_assoc]
    have g : 0 ≤ (n:ℝ)*step := by unfold step; positivity
    exact short_run hq hl hf (ih (le_min ht (by linarith)) (min_le_right _ _))
      (le_min ht (by linarith)) (min_le_left _ _)
      (by unfold step at *; rcases min_choice u (t+n*(1/8:ℝ)) with l|l <;> rw [l] <;> linarith)

end PureHeat.Lattice
