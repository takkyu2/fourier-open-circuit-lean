module

public import Heat.Incoming
public import Heat.CoverTest

/-! A finite continuous observation formula in place of the discontinuous first index. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}
variable {p : Bool} {j : Port X} {L D : ℤ}

theorem first_range (hd : dimensions d) (ha : short b a)
    (i : Port X) (r : a i.2 ∈ Set.Ioo (0:ℝ) 2) :
    first hd ha (-eps) i ∈ Finset.Icc (-12:ℤ) 0 := by
  let e := (i.2,(0:Fin d),false)
  have w (m : ℤ) : tick b a (index e m) i = a i.2 + m := by
    have q := tick_node b a e m i.1
    rw [node_eq,show endAt b i.1 e = i.2 from end_c ..] at q
    rw [q]
    simp [Lattice.center,phase,slot,e]
  have u := soonest hd ha (i:=i) (u:=-eps) (k:=index e 0) (by
    rw [w,Int.cast_zero];linarith [r.1,eps_pos])
  have v : index e (-3) ≤ first hd ha (-eps) i := by
    by_contra! p
    have z := tick_strict hd ha i p
    have y := upcoming hd ha (-eps) i
    rw [w] at z
    unfold eps step at *
    norm_num at z
    linarith [r.2]
  have p : index e 0 = 0 := by simp [e,index,label]
  have q : -12 ≤ index e (-3) := by
    simp [e,index,label]
    rcases hd with rfl|rfl <;> norm_num
  exact Finset.mem_Icc.mpr ⟨q.trans v,u.trans_eq p⟩

def marks (b : Moves X d) (a : X → ℝ) (i : Port X) (k : ℤ) :=
  G (-tick b a (k-1) i) - G (-tick b a k i)

def scatteringRead (b : Moves X d) (a : X → ℝ) (c : Coeff X) (t : ℝ)
    (n : ℕ) (i : Port X) :=
  ∑ k ∈ Finset.Icc (-12:ℤ) 1, marks b a i k * taggedFrom b a c t n i k

theorem marked [Fintype X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (hy : 0 ≤ t) (c : Coeff X) (l : t+2*eps ≤ n*step) (i : Port X)
    (r : a i.2 ∈ Set.Ioo (0:ℝ) 2) :
    pairing c (Response.response T b a t i) = scatteringRead b a c t n i := by
  let z := first hd ha (-eps) i
  have p (j) (h : j < z) : G (-tick b a j i) = 1 :=
    G_right (by linarith [before_first hd ha i (-eps) h])
  have q (j) (h : z < j) : G (-tick b a j i) = 0 := by
    have v := tick_strict hd ha i h
    have w : -eps < tick b a z i := upcoming hd ha (-eps) i
    unfold step at v
    apply G_left
    unfold eps at *
    linarith
  let S : Finset ℤ := {z,z+1}
  have a₀ : S ⊆ Finset.Icc (-12:ℤ) 1 := by
    have u := Finset.mem_Icc.mp (first_range hd ha i r)
    change -12 ≤ z ∧ z ≤ 0 at u
    intro m hm
    simp only [S,mem_insert,mem_singleton] at hm
    rw [mem_Icc];omega
  rw [two_tags hd ha ht hy c l,scatteringRead,← sum_subset a₀]
  · rw [show S = insert z {z+1} from rfl,sum_insert (by simp),sum_singleton,
      marks,marks,p (z-1) (by omega),q (z+1) (by omega),sub_zero,add_sub_cancel_right]
  · intro m _ v
    simp only [S,mem_insert,mem_singleton] at v
    unfold marks
    rcases lt_or_ge m z with y|y
    · rw [p _ (by omega),p _ y,sub_self,zero_mul]
    · rw [q _ (by omega),q _ (by omega),sub_self,zero_mul]


theorem read_continuous (b : Moves X d) (c : Coeff X)
    (t : ℝ) (n : ℕ) (i : Port X) :
    Continuous (fun a => scatteringRead b a c t n i) := by
  refine continuous_finsetSum _ fun k _ => ?_
  have w (m) : Continuous (fun a => tick b a m i) := by
    unfold tick Lattice.center phase;fun_prop
  have p : Continuous (fun a => forecast b a 0 c g t n k i) :=
    forecast_cont (c:=fun _ => c) (t:=fun _ => t) continuous_id
      (fun _ => continuous_const) continuous_const g_cont b 0 n k i
  unfold marks taggedFrom;fun_prop

theorem read_project {p : Sites d → X} (hp : Cover b p) (a : X → ℝ)
    (c : Coeff X) (t : ℝ) (n : ℕ) (i : Port (Sites d)) :
    scatteringRead (axes d) (a ∘ p) (pull p c) t n i =
      scatteringRead b a c t n (projectPort p i) := by
  have w (k : ℤ) : tick (axes d) (a ∘ p) k i = tick b a k (projectPort p i) := by
    rw [tick,tick,← project_visit hp]
    rfl
  have v (k : ℤ) : forecast (axes d) (a ∘ p) 0 (pull p c) g t n k i =
      forecast b a 0 c g t n k (projectPort p i) := by
    simpa only [sub_zero,Function.comp_def] using cover_test hp a 0 c g t 0 n k i
  simp only [scatteringRead,marks,taggedFrom,v,w,
    project_avg hp _ (c:=c) (c':=pull p c) (fun _ => rfl),project_visit hp]
  rfl

end PureHeat.Reply
