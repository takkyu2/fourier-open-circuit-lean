module

public import Heat.Tree

/-! Stopping at the first physical layer with elapsed time below three. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Classical
variable {d : ℕ} {a : Sites d → ℝ} {q : ℝ → Coeff (Sites d)} {t u : ℝ}
  {x y : Sites d} {k : ℤ}

abbrev Ancestry (d : ℕ) := Tree (Sites d × ℤ)

variable [NeZero d]

inductive Walk (a : Sites d → ℝ) (t : ℝ) : Sites d → ℤ → Ancestry d → Prop where
  | stop {x : Sites d} {k : ℤ} (h : stamp d a x k ∈ Set.Icc t (t+3)) : Walk a t x k (.leaf (x,k))
  | next {x : Sites d} {k : ℤ} {l r s : Ancestry d} (h : t + 3 ≤ stamp d a x (k+1))
      (p : Walk a t x k l)
      (f : Walk a t (axes d (axis d k) x) k r)
      (b : Walk a t ((axes d (axis d k)).symm x) k s) :
      Walk a t x (k+1) (.join l (.join r s))

omit [NeZero d] in
theorem previous (hd : dimensions d) (ha : short (axes d) a) (h : Adj (axes d) x y)
    (k : ℤ) :
    stamp d a y k + (1/3:ℝ) ≤ stamp d a x (k+1) ∧ stamp d a x (k+1) ≤ stamp d a y k + 2 := by
  have := abs_le.mp (ha.stamp_adj h k)
  constructor <;> linarith [stamp_add hd a x k]

theorem walk_exists (hd : dimensions d) (ha : short (axes d) a)
    (ht : t ≤ stamp d a x k) : ∃ w, Walk a t x k w := by
  obtain ⟨n,e⟩ := exists_nat_gt (3*(stamp d a x k - t))
  induction n generalizing x k with
  | zero => simp at e;linarith
  | succ n ih =>
    by_cases h : stamp d a x k ≤ t + 3
    · exact ⟨_,.stop ⟨ht,h⟩⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    have g {y} (h' : Adj (axes d) x y) : ∃ w, Walk a t y k w := by
      have z := previous hd ha h' k
      push_cast at e
      exact ih (by linarith) (by linarith)
    obtain ⟨l,p⟩ := g (y:=x) (.inl rfl)
    obtain ⟨r,f⟩ := g (y:=axes d (axis d k) x) (.inr ⟨_,.inl rfl⟩)
    obtain ⟨s,b⟩ := g (y:=(axes d (axis d k)).symm x) (.inr ⟨_,.inr rfl⟩)
    exact ⟨_,.next (le_of_not_ge h) p f b⟩

variable {w : Ancestry d}

theorem Walk.represent (hw : Walk a t x k w) (f : ℤ → Sites d → ℝ)
    (h : ∀ x k, t + 3 ≤ stamp d a x (k+1) →
      f (k+1) x = lazyStep (axes d) (axis d k) (f k) x) :
    w.val (fun z => f z.2 z.1) = f k x := by
  induction hw with
  | stop => rfl
  | @next x k l r s g _ _ _ ih1 ih2 ih3 =>
    rw [Tree.val,Tree.val,ih1,ih2,ih3,h x k g,lazyStep]
    ring

theorem Walk.localT (hw : Walk a t x k w) (hd : dimensions d) (ha : short (axes d) a)
    (hq : Solves (axes d) a t q) : w.val (fun z => Lattice.localT d a q z.2 z.1) =
      Lattice.localT d a q k x :=
  hw.represent _ (recurrence hd ha hq)

theorem Walk.info (hw : Walk a t x k w) (hd : dimensions d) (ha : short (axes d) a) :
    w.all (fun z => stamp d a z.1 z.2 ∈ Set.Icc t (t+3) ∧ 0 ≤ (k:ℝ)-z.2 ∧
      (k:ℝ)-z.2 ≤ 3*(stamp d a x k-t)) := by
  induction hw with
  | stop h =>
    exact ⟨h,by simp,by simp;linarith [h.1]⟩
  | @next x k l r s h _ _ _ ih1 ih2 ih3 =>
    have g {y : Sites d} {w : Ancestry d} (a₁ : Adj (axes d) x y)
        (f : w.all (fun z => stamp d a z.1 z.2 ∈ Set.Icc t (t+3) ∧ 0 ≤ (k:ℝ)-z.2 ∧
          (k:ℝ)-z.2 ≤ 3*(stamp d a y k-t))) :
        w.all (fun z => stamp d a z.1 z.2 ∈ Set.Icc t (t+3) ∧ 0 ≤ ((k+1:ℤ):ℝ)-z.2 ∧
          ((k+1:ℤ):ℝ)-z.2 ≤ 3*(stamp d a x (k+1)-t)) := by
      refine Tree.all_imp f fun z hz => ⟨hz.1,?_,?_⟩ <;> push_cast <;>
        linarith [hz.2,previous hd ha a₁ k]
    exact ⟨g (.inl rfl) ih1,g (.inr ⟨axis d k,.inl rfl⟩) ih2,
      g (.inr ⟨axis d k,.inr rfl⟩) ih3⟩

theorem Walk.approx (hw : Walk a t x k w) (hd : dimensions d) (ha : short (axes d) a)
    (hq : Solves (axes d) a t q) {f : Sites d → ℝ} {L δ : ℝ} (hl : 0 ≤ L)
    (hf : Grad (axes d) f L) (h : Close (q t) f δ) :
    |Lattice.localT d a q k x - w.val (fun z => f z.1)| ≤ δ+24*L := by
  rw [← hw.localT hd ha hq]
  apply Tree.err
  refine Tree.all_imp (hw.info hd ha) fun z hz => ?_
  have h' := initial_run hq hl hf h 24 hz.1.1 (by norm_num [step]; linarith [hz.1.2]) (false,z.1)
  norm_num at h'
  exact h'

end PureHeat.Lattice
