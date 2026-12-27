module

public import Heat.Counts

/-! Finite causal windows on lifted lattices. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Classical
variable {d : ℕ} {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)} {t u : ℝ}
  {x y : Sites d} {k : ℤ}

def Boxed (B : ℝ) (x : Sites d) : Prop := ∀ j, |(x j:ℝ)| ≤ B

variable {B C : ℝ}

theorem Boxed.mono (h : Boxed B x) (g : B ≤ C) : Boxed C x := fun j => (h j).trans g

theorem Boxed.adj (h : Boxed B x) (g : Adj (axes d) x y) : Boxed (B+1) y := by
  rcases g with rfl|⟨j,rfl|rfl⟩
  · exact h.mono (by linarith)
  · intro l
    rw [axes_app,Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h l) (by split <;> norm_num))
  · intro l
    rw [axes_symm,Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add (h l) (by split <;> norm_num))

theorem Walk.finite [NeZero d] {w : Ancestry d} (hw : Walk a t x k w) (hx : Boxed B x) :
    w.all (fun z => Boxed (B+((k:ℝ)-z.2)) z.1) := by
  induction hw generalizing B with
  | stop => simpa [Tree.all]
  | @next x k l r s h _ _ _ p f b =>
    have e (n : ℤ) : B+(((k+1:ℤ):ℝ)-n) = B+1+((k:ℝ)-n) := by push_cast;ring
    simp_rw [e]
    exact ⟨p (hx.mono (by linarith)),f (hx.adj (.inr ⟨axis d k,.inl rfl⟩)),
      b (hx.adj (.inr ⟨axis d k,.inr rfl⟩))⟩


def CloseOn (q : Coeff (Sites d)) (f : Sites d → ℝ) (B δ : ℝ) :=
  ∀ i, Boxed B i.2 → |q i - f i.2| ≤ δ

variable {f : Sites d → ℝ} {δ L v : ℝ}

theorem cone_step (hq : Solves (axes d) a t q) (hl : 0 ≤ L) (hf : Grad (axes d) f L)
    (h : CloseOn (q u) f (B+1) δ) (ht : t ≤ u) (hu : u ≤ v) (hv : v ≤ u + step) :
    CloseOn (q v) f B (δ+L) := by
  intro i hi
  by_cases x : idle (wiring (axes d)) (active (phase d a) u v) i
  · rw [(hq _ _ ht hu hv).2 i x];exact (h i (hi.mono (by linarith))).trans (by linarith)
  unfold idle at x; push Not at x
  obtain ⟨e,he,p,rfl⟩ := x
  have g (side : Bool) :
      |q u (node (wiring (axes d)) e side) - f (node (wiring (axes d)) e p).2| ≤ δ+L := by
    simp only [node_eq] at hi ⊢
    have a' := edge_adj (axes d) e p side
    exact le_trans (abs_sub_le _ (f (endAt (axes d) side e)) _)
      (add_le_add (h (side,_) (hi.adj a')) (a'.bound hl hf))
  rw [(hq u v ht hu hv).1 e he]
  unfold Stats.average
  rw [abs_le]
  have g₁ := abs_le.mp (g false)
  have g₂ := abs_le.mp (g true)
  simp only [node,Bool.false_eq_true,↓reduceIte] at g₁ g₂ ⊢
  constructor <;> linarith

theorem cone_run (hq : Solves (axes d) a t q) (hl : 0 ≤ L) (hf : Grad (axes d) f L)
    (n : ℕ) (h : CloseOn (q t) f (B+n) δ) (ht : t ≤ u) (hu : u ≤ t+n*step) :
    CloseOn (q u) f B (δ+n*L) := by
  induction n generalizing B u with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hu h ⊢
    rwa [le_antisymm hu ht]
  | succ n ih =>
    push_cast at h hu ⊢
    rw [add_mul,one_mul,← add_assoc]
    rw [add_comm (n:ℝ),← add_assoc] at h
    have g : 0 ≤ (n:ℝ)*step := by unfold step; positivity
    exact cone_step hq hl hf (ih h (le_min ht (by linarith)) (min_le_right _ _))
      (le_min ht (by linarith)) (min_le_left _ _)
      (by unfold step at *; rcases min_choice u (t+n*(1/8:ℝ)) with l|l <;> rw [l] <;> linarith)

theorem Walk.cone [NeZero d] {w : Ancestry d} (hw : Walk a t x k w)
    (hd : dimensions d) (ha : short (axes d) a)
    (hq : Solves (axes d) a t q) (hl : 0 ≤ L) (hf : Grad (axes d) f L)
    (hx : Boxed B x) (h : CloseOn (q t) f C δ)
    (hc : B + 3*age a t x k + 24 ≤ C) :
    |Lattice.localT d a q k x - w.val (fun z => f z.1)| ≤ δ+24*L := by
  rw [← hw.localT hd ha hq]
  apply Tree.err
  refine Tree.all_imp (Tree.all_and (hw.info hd ha) (hw.finite hx)) fun z hz => ?_
  have l : CloseOn (q t) f (B + 3*age a t x k + (↑(24:ℕ):ℝ)) δ :=
    fun i hi => h i (hi.mono (by norm_num;exact hc))
  have g := cone_run hq hl hf 24 l hz.1.1.1 (by norm_num [step];linarith [hz.1.1.2])
    (false,z.1) (hz.2.mono (add_le_add_right hz.1.2.2 _))
  norm_num at g
  exact g

end PureHeat.Lattice
