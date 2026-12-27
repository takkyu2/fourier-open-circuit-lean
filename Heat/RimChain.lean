module

public import Heat.Reachable

/-! Successive short constraints on every seam, for arbitrary aspect ratios. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice Classical
variable {d : ℕ} {k l : Size d} {j : Fin d}
    {b : Moves (Blocks k l) d} {S R : Finset (Blocks k l)}

def Allowed (b : Moves (Blocks k l) d) (S R : Finset (Blocks k l)) (x : Blocks k l → ℝ) :=
  0 < anchored b S x ∧ ∀ i ∈ R, |x i| < 1/512

def ClosedRim (b : Moves (Blocks k l) d) (S R : Finset (Blocks k l)) (j : Fin d) :=
  ∀ i ∈ rim k l j, (∀ x, Allowed b S R x → |x i| ≤ l.L j + 1) → i ∈ R

theorem Joined.zeroPlane (h : Joined b S) (g : ClosedRim b S R j) (i : Blocks k l) :
    ∃ a, a ∈ R ∧ a.2 j = 0 ∧ ∃ n : ℕ, (b j)^[n] a = i := by
  refine h.based (fun y => ∃ a ∈ R, a.2 j = 0 ∧ ∃ n : ℕ, (b j)^[n] a = y) ?_ ?_ i
  · intro a ha
    have e : a.2 j = 0 := by rw [h.anchor a ha];rfl
    refine ⟨a,g a (mem_rim.mpr (.inl e)) (fun x hx => ?_),e,0,rfl⟩
    linarith [(anchored_pos.mp hx.1).2 a ha, Nat.cast_nonneg (α:=ℝ) (l.L j)]
  · rintro z ⟨a,ha,e,n,rfl⟩ p
    by_cases q : p = j
    · subst p
      exact ⟨a,ha,e,n+1,Function.iterate_succ_apply' ..⟩
    have a' : (b p a).2 j = 0 := by
      rw [h.next]
      simp [geometry,periodic,Pi.single_eq_of_ne (Ne.symm q),e]
    refine ⟨b p a,g _ (mem_rim.mpr (.inl a')) ?_,a',n,(h.comm j p).iterate_left n a⟩
    intro x hx
    have v := (anchored_pos.mp hx.1).1 p a
    have y := abs_sub_le (x (b p a)) (x a) 0
    simp only [sub_zero] at y
    linarith [hx.2 a ha,Nat.cast_nonneg (α:=ℝ) (l.L j)]

theorem Joined.line_bound (h : Joined b S) (g : ClosedRim b S R j)
    {a : Blocks k l} (ha : a ∈ R) (n : ℕ) :
    ∀ x, Allowed b S R x →
      |x ((b j)^[n] a)| ≤ ((((b j)^[n] a).2 j).val:ℝ) + 1/512 := by
  induction n with
  | zero =>
    intro x hx
    exact (hx.2 a ha).le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  | succ n ih =>
    let z := (b j)^[n] a
    have v : (b j z).2 j = z.2 j+1 := by rw [h.next];simp [geometry,periodic]
    have p (x) (hx : Allowed b S R x) :
        |x (b j z)| ≤ ((z.2 j).val:ℝ) + 1/512 + 1/64 := by
      have y := abs_sub_le (x (b j z)) (x z) 0
      simp only [sub_zero] at y
      have s := ih x hx
      change |x z| ≤ _ at s
      have r := (anchored_pos.mp hx.1).1 j z
      linarith
    rw [Function.iterate_succ_apply']
    change ∀ x, Allowed b S R x → |x (b j z)| ≤ (((b j z).2 j).val:ℝ) + 1/512
    rcases increment (z.2 j) with q|⟨q,u⟩
    · intro x hx
      rw [v,q,Nat.cast_add,Nat.cast_one]
      linarith [p x hx]
    · have a₀ : b j z ∈ R := by
        refine g _ (mem_rim.mpr (.inl (v.trans ((ZMod.val_eq_zero _).mp q)))) ?_
        intro x hx
        have k : ((z.2 j).val:ℝ) + 1 = l.L j := by exact_mod_cast u
        linarith [p x hx]
      intro x hx
      rw [v,q,Nat.cast_zero,zero_add]
      exact (hx.2 _ a₀).le

theorem Joined.chain (h : Joined b S) (j : Fin d) :
    Chain (rim k l j) (anchored b S) (l.L j) := by
  intro R a e
  by_contra! f
  have g : ClosedRim b S R j := by
    intro i hi y
    by_contra r
    obtain ⟨x,p,q,t⟩ := f i hi r
    exact (y x ⟨p,q⟩).not_gt t
  apply e
  refine Subset.antisymm a fun i hi => ?_
  obtain ⟨z,k,_,n,rfl⟩ := h.zeroPlane g i
  refine g _ hi fun x hx => ?_
  have r : ((((b j)^[n] z).2 j).val:ℝ) < l.L j := by
    exact_mod_cast (((b j)^[n] z).2 j).val_lt
  linarith [h.line_bound g k n x hx]

end PureHeat.PL
