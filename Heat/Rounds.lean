module

public import Heat.Trace
public import Heat.Layer

/-! From ordered single-port events to a cycle of one-axis diffusion operators. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Classical

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {q : ℝ → Coeff X}
  {t u v : ℝ} {i : X} {p : Bool} {j l : Fin d} {k m n : ℤ}

theorem label_surj [NeZero d] (k : ℤ) : ∃ (j : Fin d) (m : ℤ), label j m = k := by
  have h : (0 : ℤ) < d := by exact_mod_cast NeZero.pos d
  have l := Int.emod_nonneg k h.ne'
  have r := Int.emod_lt_of_pos k h
  refine ⟨⟨(k % d).toNat,by omega⟩,k / d,?_⟩
  unfold label
  rw [Int.toNat_of_nonneg l,Int.emod_add_mul_ediv]

def axis (d : ℕ) [NeZero d] (k : ℤ) : Fin d := (label_surj k).choose
def turn (d : ℕ) [NeZero d] (k : ℤ) : ℤ := (label_surj (d:=d) k).choose_spec.choose

@[simp] theorem label_axis [NeZero d] (k : ℤ) : label (axis d k) (turn d k) = k :=
  (label_surj k).choose_spec.choose_spec

@[simp] theorem axis_label [NeZero d] (j : Fin d) (m : ℤ) : axis d (label j m) = j :=
  (label_inj (label_axis _)).1

def stamp (d : ℕ) (a : X → ℝ) (i : X) (k : ℤ) : ℝ := a i + (k:ℝ)/d
def crossAt (d : ℕ) (a : X → ℝ) (i : X) (k : ℤ) : ℝ := a i + ((k:ℝ)+1/2)/d
def localT (d : ℕ) (a : X → ℝ) (q : ℝ → Coeff X) (k : ℤ) (i : X) :=
  q (stamp d a i k) (false,i)
def lazyStep (b : Moves X d) (j : Fin d) (f : X → ℝ) (i : X) :=
  (2*f i + f (b j i) + f ((b j).symm i))/4

theorem c_time (hd : dimensions d) (a : X → ℝ) (i : X) (j : Fin d) (m : ℤ) :
    center a (i,j,false) m = stamp d a i (label j m) := by
  rw [center_index hd]; simp [index,stamp]
  rcases hd with rfl|rfl <;> norm_num; ring

theorem z_time (hd : dimensions d) (a : X → ℝ) (i : X) (j : Fin d) (m : ℤ) :
    center a (i,j,true) m = crossAt d a i (label j m) := by
  rw [center_index hd]; simp [index,crossAt]
  rcases hd with rfl|rfl <;> norm_num <;> ring

theorem same_index {e f : Links X d} (h : endAt b p e = endAt b p f)
    (g : index e m = index f n) : e = f ∧ m = n := by
  unfold index at g
  have l : label e.2.1 m = label f.2.1 n := by split_ifs at g <;> omega
  have r : e.2.2 = f.2.2 := by rw [l] at g; split_ifs at g <;> simp_all
  have a := label_inj l
  exact ⟨by calc
    e = wire b p (endAt b p e) e.2.1 e.2.2 := (wire_end ..).symm
    _ = f := by rw [h,a.1,r,wire_end],a.2⟩

theorem short.ordered (hd : dimensions d) (ha : short b a) {e f : Links X d}
    (h : endAt b p e = endAt b p f) (g : center a e m < center a f n) :
    index e m < index f n := by
  rcases lt_trichotomy (index e m) (index f n) with l|l|l
  · exact l
  · obtain ⟨rfl,rfl⟩ := same_index h l; exact absurd g (lt_irrefl _)
  · have := ha.earlier hd h.symm l
    unfold step at this; linarith

@[simp] theorem node_eq (b : Moves X d) (e : Links X d) (p : Bool) :
    node (wiring b) e p = (p,endAt b p e) := by cases p <;> rfl

theorem short.gap (hd : dimensions d) (ha : short b a) {e f : Links X d}
    (h : endAt b p e = endAt b p f) (g : index e m + 1 = index f n)
    (l : center a e m ≤ u) (r : v < center a f n) :
    idle (wiring b) (active (phase d a) u v) (p,endAt b p e) := by
  rintro w ⟨s,hw,hw'⟩ p' he
  rw [node_eq,Prod.mk.injEq] at he
  obtain ⟨rfl,h'⟩ := he
  have f₁ := ha.ordered hd h'.symm (m:=m) (n:=s) (l.trans_lt hw)
  have f₂ := ha.ordered hd (h'.trans h) (m:=s) (n:=n) (lt_of_le_of_lt hw' r)
  omega

abbrev Solves (b : Moves X d) (a : X → ℝ) (t : ℝ) (q : ℝ → Coeff X) :=
  Evolves (wiring b) (phase d a) t q

theorem scatter_mean (hq : Solves b a t q) (e : Links X d) (m : ℤ)
    (ht : t ≤ center a e m - step) (p : Bool) :
    q (center a e m) (p,endAt b p e) =
      average (wiring b) e (q (center a e m - step)) := by
  have s : 0 < step := by norm_num [step]
  rw [← node_eq]
  exact (hq _ (center a e m) ht (by linarith) (by linarith)).1 e ⟨m,by change _ < center a e m;linarith,le_rfl⟩ _


@[simp] theorem end_c (b : Moves X d) (p : Bool) (i : X) (j : Fin d) :
    endAt b p (i,j,false) = i := by cases p <;> rfl

theorem c_out (hd : dimensions d) (hq : Solves b a t q) (j : Fin d) (m : ℤ)
    (h : t ≤ stamp d a i (label j m) - step) (p : Bool) :
    q (stamp d a i (label j m)) (p,i) =
      average (wiring b) (i,j,false) (q (stamp d a i (label j m) - step)) := by
  simpa only [c_time hd,end_c] using scatter_mean hq (i,j,false) m (by rwa [c_time hd]) p

theorem before_z (hd : dimensions d) (ha : short b a) (hq : Solves b a t q)
    (i : X) (j : Fin d) (m : ℤ) (p : Bool)
    (ht : t ≤ stamp d a (endAt b p (i,j,true)) (label j m) - step)
    (hu : stamp d a (endAt b p (i,j,true)) (label j m) ≤ u)
    (hv : u < crossAt d a i (label j m)) :
    q u (p,endAt b p (i,j,true)) = localT d a q (label j m) (endAt b p (i,j,true)) := by
  let y := endAt b p (i,j,true)
  have g := ha.gap hd (p:=p) (e:=(y,j,false)) (f:=(i,j,true)) (m:=m) (n:=m)
    (end_c b p y j) (by simp [index]) (u:=stamp d a y (label j m)) (by rw [c_time hd])
    (by rwa [z_time hd] : u < center a (i,j,true) m)
  rw [end_c] at g
  have s : 0 < step := by norm_num [step]
  rw [hq.off (show t ≤ stamp d a y (label j m) from by unfold y; linarith) hu _ g,
    localT,c_out hd hq j m ht,c_out hd hq j m ht]


theorem cross_diff (hd : dimensions d) (ha : short b a) (i : X) (j : Fin d) (p : Bool)
    (k : ℤ) :
    let y := endAt b p (i,j,true)
    stamp d a y k + step < crossAt d a i k ∧
    crossAt d a i k + step < stamp d a y (k+1) ∧ stamp d a y (k+1) < crossAt d a i k + 1 := by
  have h : |a (endAt b p (i,j,true)) - a i| < 1/64 := by
    cases p
    · simp [endAt,wiring]
    · exact ha j i
  have hh := abs_lt.mp h
  dsimp only [stamp,crossAt,step]
  rcases hd with rfl|rfl <;> norm_num <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem z_out (hd : dimensions d) (ha : short b a) (hq : Solves b a t q)
    (i : X) (j : Fin d) (m : ℤ) (p : Bool)
    (ht : t + 2 ≤ crossAt d a i (label j m)) :
    q (crossAt d a i (label j m)) (p,endAt b p (i,j,true)) =
      (1/2:ℝ) * (localT d a q (label j m) i + localT d a q (label j m) (b j i)) := by
  have pre (side) := cross_diff hd ha i j side (label j m)
  have e (side) := before_z hd ha hq i j m side
    (u:=crossAt d a i (label j m) - step)
    (by
      have h := (pre side).2.1
      unfold stamp step at h ⊢
      rcases hd with rfl|rfl <;> norm_num at h ⊢ <;> linarith)
    (by linarith [(pre side).1]) (by unfold step;linarith)
  have f := scatter_mean hq (i,j,true) m (by rw [z_time hd]; unfold step; linarith) p
  rw [z_time hd] at f
  unfold Stats.average at f
  rw [f]
  exact congrArg (fun y : ℝ => (1/2:ℝ)*y) (congrArg₂ (· + ·) (e false) (e true))

theorem after_z (hd : dimensions d) (ha : short b a) (hq : Solves b a t q)
    (i : X) (j l : Fin d) (m n : ℤ) (p : Bool)
    (hl : label l n = label j m + 1)
    (ht : t + 2 ≤ crossAt d a i (label j m))
    (hu : crossAt d a i (label j m) ≤ u) (hv : u < stamp d a (endAt b p (i,j,true)) (label l n)) :
    q u (p,endAt b p (i,j,true)) =
      (1/2:ℝ) * (localT d a q (label j m) i + localT d a q (label j m) (b j i)) := by
  let y := endAt b p (i,j,true)
  have g := ha.gap hd (p:=p) (e:=(i,j,true)) (f:=(y,l,false)) (m:=m) (n:=n)
    (end_c b p y l).symm (by simp [index,hl];omega) (u:=crossAt d a i (label j m))
    (by rw [z_time hd]) (by rwa [c_time hd] : u < center a (y,l,false) n)
  exact (hq.off (by linarith) hu _ g).trans (z_out hd ha hq i j m p ht)


theorem before_c (hd : dimensions d) (ha : short b a) (hq : Solves b a t q)
    (i : X) (j l : Fin d) (m n : ℤ) (p : Bool)
    (hl : label l n = label j m + 1)
    (ht : t + 3 ≤ stamp d a (endAt b p (i,j,true)) (label l n)) :
    q (stamp d a (endAt b p (i,j,true)) (label l n) - step) (p,endAt b p (i,j,true)) =
      (1/2:ℝ) * (localT d a q (label j m) i + localT d a q (label j m) (b j i)) := by
  have f := (cross_diff hd ha i j p (label j m)).2
  rw [← hl] at f
  apply after_z hd ha hq i j l m n p hl <;> first | linarith | unfold step;linarith

theorem recursion (hd : dimensions d) (ha : short b a) (hq : Solves b a t q)
    (i : X) (j l : Fin d) (m n : ℤ) (hl : label l n = label j m + 1)
    (ht : t + 3 ≤ stamp d a i (label l n)) :
    localT d a q (label l n) i = lazyStep b j (localT d a q (label j m)) i := by
  have f := before_c hd ha hq i j l m n false hl ht
  have g := before_c hd ha hq ((b j).symm i) j l m n true hl
    (by simpa [endAt,wiring] using ht)
  simp only [endAt,wiring,Bool.false_eq_true,↓reduceIte,Equiv.apply_symm_apply] at f g
  unfold localT
  rw [c_out hd hq l n (by unfold step;linarith)]
  unfold Stats.average
  simp only [A,B,wiring,Bool.false_eq_true,↓reduceIte]
  rw [f,g]
  unfold lazyStep localT
  ring

theorem recurrence [NeZero d] (hd : dimensions d) (ha : short b a) (hq : Solves b a t q)
    (i : X) (k : ℤ) (ht : t + 3 ≤ stamp d a i (k+1)) :
    localT d a q (k+1) i = lazyStep b (axis d k) (localT d a q k) i := by
  simpa only [label_axis] using recursion hd ha hq i (axis d k) (axis d (k+1))
    (turn d k) (turn d (k+1)) (by simp) (by simpa)

end PureHeat.Lattice
