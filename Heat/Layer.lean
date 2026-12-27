module

public import Heat.Balance

/-! The order of returns at an individual A or B port is independent of the heights. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Classical

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}

def endAt (b : Moves X d) (side : Bool) : Links X d → X :=
  if side then (wiring b).dst else (wiring b).src

@[simp] theorem end_wire (b : Moves X d) (side : Bool) (i : X) (j : Fin d) (k : Bool) :
    endAt b side (wire b side i j k) = i := by
  cases side <;> cases k <;> simp [endAt,wire,wiring]

@[simp] theorem wire_end (b : Moves X d) (side : Bool) (e : Links X d) :
    wire b side (endAt b side e) e.2.1 e.2.2 = e := by
  rcases e with ⟨x,j,k⟩
  cases side <;> cases k <;> simp [endAt,wire,wiring]

def label (j : Fin d) (m : ℤ) : ℤ := (j.val:ℤ) + (d:ℤ)*m

theorem label_inj {j k : Fin d} {m n : ℤ} (h : label j m = label k n) : j = k ∧ m = n := by
  unfold label at h
  have hi := period_inj d (i := 2*j.val) (j := 2*k.val) (m := m) (n := n)
    (by omega) (by omega) (by push_cast; linarith)
  exact ⟨Fin.ext (by omega),hi.2⟩

def index (e : Links X d) (m : ℤ) := 2 * label e.2.1 m + if e.2.2 then 1 else 0

def center (a : X → ℝ) (e : Links X d) (m : ℤ) : ℝ := phase d a e + m

theorem center_index (hd : dimensions d) (a : X → ℝ) (e : Links X d) (m : ℤ) :
    center a e m = a e.1 + (index e m : ℝ) / (2*d) := by
  unfold center phase slot index label
  split <;> rcases hd with rfl|rfl <;> push_cast <;> ring

theorem short.earlier (hd : dimensions d) (ha : short b a) {side : Bool}
    {e f : Links X d} {m n : ℤ} (he : endAt b side e = endAt b side f)
    (hn : index e m < index f n) : center a e m + step < center a f n := by
  have h : (wiring b).src e = (wiring b).src f ∨ (wiring b).dst e = (wiring b).dst f := by
    cases side
    · exact .inl he
    · exact .inr he
  have h' : (index e m : ℝ) + 1 ≤ index f n := by exact_mod_cast Int.add_one_le_of_lt hn
  have near := abs_lt.mp (ha.near h)
  rw [center_index hd,center_index hd]
  rcases hd with rfl|rfl <;> norm_num [step] <;> linarith

def atPort (b : Moves X d) (a : X → ℝ) (side : Bool) (i : X) (j : Fin d)
    (k : Bool) (m : ℤ) := center a (wire b side i j k) m

theorem short.port_order (hd : dimensions d) (ha : short b a) {side : Bool} {i : X}
    {j l : Fin d} {k r : Bool} {m n : ℤ}
    (hn : 2*label j m + (if k then 1 else 0) < 2*label l n + (if r then 1 else 0)) :
    atPort b a side i j k m + step < atPort b a side i l r n :=
  ha.earlier hd (side := side) (by simp) hn

/-- The two ports need not leave their common C at the same Z. -/
def lit (b : Moves X d) (a : X → ℝ) (side : Bool) (i : X) (j : Fin d) (t : ℝ) : Prop :=
  ∃ m : ℤ, atPort b a side i j false m ≤ t ∧ t < atPort b a side i j true m

variable {t u : ℝ} {side : Bool} {i : X} {j : Fin d} {k : Bool} {m : ℤ}

theorem short.lit_at (hd : dimensions d) (ha : short b a) (h : u ≤ t+step)
    (he : atPort b a side i j k m ∈ Set.Ioc t u) (l : Fin d) :
    (lit b a side i l t ↔ l = j ∧ k = true) ∧ (lit b a side i l u ↔ l = j ∧ k = false) := by
  have uniq (v : ℝ) (hv : t ≤ v) (hv' : v ≤ u) {n : ℤ}
      (h1 : atPort b a side i l false n ≤ v) (h2 : v < atPort b a side i l true n) :
      l = j ∧ n = m := by
    apply label_inj
    rcases lt_trichotomy (label l n) (label j m) with lt|eq|gt
    · have g := ha.port_order hd (side := side) (i := i) (j := l) (m := n) (k := true) (l := j) (n := m) (r := k)
        (by split_ifs <;> omega)
      linarith [he.2]
    · exact eq
    · have g := ha.port_order hd (side := side) (i := i) (j := j) (m := m) (k := k) (l := l) (n := n) (r := false)
        (by split_ifs <;> omega)
      linarith [he.1]
  have g := ha.port_order hd (side := side) (i := i) (j := j) (l := j) (k := false)
    (r := true) (m := m) (n := m) (by simp)
  have tu := he.1.le.trans he.2
  constructor
  · constructor
    · rintro ⟨n,h1,h2⟩
      obtain ⟨rfl,rfl⟩ := uniq t le_rfl tu h1 h2
      exact ⟨rfl,by cases k <;> first | rfl | linarith [he.1]⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨m,by linarith [he.2],he.1⟩
  · constructor
    · rintro ⟨n,h1,h2⟩
      obtain ⟨rfl,rfl⟩ := uniq u tu le_rfl h1 h2
      exact ⟨rfl,by cases k <;> first | rfl | linarith [he.2]⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨m,he.2,by linarith [he.1]⟩

theorem lit_off (h : t ≤ u) (he : ¬Wiring.onPort (endAt b side) (active (phase d a) t u) i)
    (j : Fin d) : lit b a side i j u ↔ lit b a side i j t := by
  have iff (k : Bool) (n : ℤ) : atPort b a side i j k n ≤ u ↔ atPort b a side i j k n ≤ t := by
    refine ⟨fun hu => le_of_not_gt fun ht => he ?_,fun ht => ht.trans h⟩
    exact ⟨wire b side i j k,⟨n,ht,hu⟩,end_wire ..⟩
  unfold lit
  simp_rw [← not_le,iff]

end PureHeat.Lattice
