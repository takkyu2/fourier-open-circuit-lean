module

public import Heat.FixedField
public import Heat.BinRate

/-! Local weights insensitive to the distinguished seed on a specified family of edges. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate

def net (l : Size d) := wiring (geometry l)
def look (e : Wire l) (x : Gas l) := (net l).get x e

def hits (z : Env l) (t u : ℝ) := active (phase d z.1.1) t u

variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

theorem look_other {x : Gas l} (h : e ≠ f) (q : ℝ) :
    look e (put b f x q) = look e x := by
  cases b <;> simp [look,Wiring.get,put,h]

@[fun_prop] theorem look_meas (e : Wire l) : Measurable (look e) :=
  Wiring.measurable_get (net l) e

theorem look_pre (e : Wire l) (x : Gas l) (q : ℝ) :
    look e (put false e x q) = ((look e x).1,q,(look e x).2.2) := by
  simp [look,Wiring.get,put]

theorem look_post (e : Wire l) (x : Gas l) (q : ℝ) :
    look e (put true e x q) = ((look e x).1,(look e x).2.1,q) := by
  simp [look,Wiring.get,put]

structure Shield (b : Bool) (E : ColumnAt l) (M : ℝ) (n : ℕ) (W : Window l) : Prop where
  nn : 0 ≤ M
  meas : ∀ i, Measurable (W i)
  size : ∀ i x, safe x.2 → |W i x| ≤ M
  fixed : ∀ i z x q, W i (z,put b (E i) x q) = W i (z,x)
  rare : ∀ z f, ∃ s : Finset (SitesOf l), s.card ≤ n ∧
    ∀ i, i ∉ s → ∀ x q, W i (z,put b f x q) = W i (z,x)

theorem Shield.mul (h : Shield b E M n W) (k : Shield b E B m V) :
    Shield b E (M*B) (n+m) (fun i x => W i x * V i x) := by
  refine ⟨mul_nonneg h.nn k.nn,fun i => (h.meas i).mul (k.meas i),?_,?_,?_⟩
  · intro i x hx
    rw [abs_mul]
    exact mul_le_mul (h.size i x hx) (k.size i x hx) (abs_nonneg _) h.nn
  · intro i z x q
    rw [h.fixed,k.fixed]
  · intro z f
    obtain ⟨s,hs,u⟩ := h.rare z f
    obtain ⟨t,ht,v⟩ := k.rare z f
    refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add hs ht),?_⟩
    intro i hi x q
    rw [u i (fun p => hi (mem_union_left _ p)),v i (fun p => hi (mem_union_right _ p))]

theorem inject_single {A I : Type*} [Fintype I] {E : I → A} (h : Function.Injective E) (a : A) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ i, i ∉ s → E i ≠ a := by
  by_cases m : ∃ i, E i = a
  · obtain ⟨i,rfl⟩ := m
    exact ⟨{i},by simp,fun j hj k => hj (by simp [h k])⟩
  exact ⟨∅,by simp,fun j _ k => m ⟨j,k⟩⟩

theorem scant_sum {I : Type*} [Fintype I] {f g : I → ℝ}
    {s : Finset I} (hs : s.card ≤ n) (hb : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ B) (hide : ∀ i, i ∉ s → f i = g i) :
    |∑ i, f i - ∑ i, g i| ≤ n * (2*B) := by
  rw [← sum_sub_distrib,← sum_subset (subset_univ s)
    (show ∀ i ∈ univ, i ∉ s → f i-g i = 0 from fun i _ u => sub_eq_zero.mpr (hide i u))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i) (_ : i ∈ s) : |f i-g i| ≤ 2*B := by
    rw [two_mul];exact (abs_sub _ _).trans (add_le_add (hf i) (hg i))
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

def marked (E : ColumnAt l) (W : Window l) (P : State → ℝ) : Window l :=
  fun i x => W i x * P (look (E i) x.2)

def cancels (b : Bool) (P : State → ℝ) :=
  ∀ z, clean z → (∫ q, P (if b then (z.1,z.2.1,q) else (z.1,q,z.2.2)) ∂coin) = 0

end PureHeat.Charges
