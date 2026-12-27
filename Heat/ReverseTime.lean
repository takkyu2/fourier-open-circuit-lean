module

public import Heat.Mate

/-! Quiet cuts and reversal of the axial schedule in dimensions one and two. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs PureHeat.Lattice Classical
variable {X E : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r z : ℝ} {p q : ℝ → Coeff X}

def Quiet (c : E → ℝ) (t : ℝ) := ∀ e, ∀ m : ℤ, c e + m ≠ t

theorem right_gap [Finite E] (c : E → ℝ) (u : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Quiet c (u+h) ∧ active c u (u+h) = ∅ := by
  let g (e) := c e + (⌊u-c e⌋:ℝ) + 1 - u
  have k (e) : 0 < g e := by unfold g; linarith [Int.lt_floor_add_one (u-c e)]
  have a₁ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, h < g e :=
    eventually_all.mpr fun e => (gt_mem_nhds (k e)).filter_mono nhdsWithin_le_nhds
  filter_upwards [a₁,self_mem_nhdsWithin] with h hh hp
  have hp' : 0 < h := hp
  have a (e) (m : ℤ) (l : u < c e+m) : u+h < c e+m := by
    have w : ⌊u-c e⌋ < m := Int.floor_lt.mpr (by linarith)
    have f : (⌊u-c e⌋:ℝ)+1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt w
    have y := hh e;unfold g at y;linarith
  refine ⟨fun e m e' => (a e m (by linarith)).ne e'.symm,Set.eq_empty_of_forall_notMem ?_⟩
  rintro e ⟨m,l,r⟩
  exact (a e m l).not_ge r

theorem quiet_between [Finite E] (c : E → ℝ) (h : u < v) :
    ∃ t ∈ Set.Ioo u v, Quiet c t := by
  have pos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  obtain ⟨s,⟨k,_⟩,p,y⟩ :=
    ((right_gap c u).and (pos.and
      ((gt_mem_nhds (sub_pos.mpr h)).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨u+s,⟨by linarith,by linarith⟩,k⟩

def reverseHeights (d : ℕ) (a : X → ℝ) (x : X) := -a x-1/d

def mirror (e : Links X d) : Links X d :=
  (e.1,if e.2.2 then e.2.1 else Fin.rev e.2.1,e.2.2)

theorem mirror_sq (e : Links X d) : mirror (mirror e) = e := by
  rcases e with ⟨x,j,p⟩;cases p <;> simp [mirror]

theorem mirror_node (b : Moves X d) (e : Links X d) (s : Bool) :
    node (wiring b) (mirror e) s = node (wiring b) e s := by
  rcases e with ⟨x,j,p⟩; cases s <;> cases p <;> rfl

theorem reverse_short (ha : short b a) : short b (reverseHeights d a) := by
  intro j i
  rw [reverseHeights,reverseHeights,sub_sub_sub_cancel_right,neg_sub_neg,abs_sub_comm]
  exact ha j i

theorem mirror_clock (hd : dimensions d) (a : X → ℝ) (e : Links X d) :
    ∃ k : ℤ, phase d a e + phase d (reverseHeights d a) (mirror e) = k := by
  rcases e with ⟨i,j,p⟩
  rcases hd with rfl|rfl
  · fin_cases j;cases p
    · exact ⟨-1,by norm_num [phase,slot,reverseHeights,mirror,Fin.rev];ring⟩
    · exact ⟨0,by norm_num [phase,slot,reverseHeights,mirror];ring⟩
  · fin_cases j <;> cases p
    · exact ⟨0,by norm_num [phase,slot,reverseHeights,mirror,Fin.rev]⟩
    · exact ⟨0,by norm_num [phase,slot,reverseHeights,mirror];ring⟩
    · exact ⟨0,by norm_num [phase,slot,reverseHeights,mirror,Fin.rev]⟩
    · exact ⟨1,by norm_num [phase,slot,reverseHeights,mirror];ring⟩


theorem reflect_active (hd : dimensions d) (hu : Quiet (phase d a) u)
    (hv : Quiet (phase d a) v) (e : Links X d) :
    mirror e ∈ active (phase d (reverseHeights d a)) (-v) (-u) ↔ e ∈ active (phase d a) u v := by
  obtain ⟨k,h⟩ := mirror_clock hd a e
  constructor
  · rintro ⟨m,l,r⟩
    refine ⟨-k-m,lt_of_le_of_ne ?_ (hu _ _).symm,?_⟩ <;> push_cast <;> linarith
  · rintro ⟨m,l,r⟩
    have q := lt_of_le_of_ne r (hv e m)
    refine ⟨-k-m,?_,?_⟩ <;> push_cast <;> linarith

theorem idle_mirror (hd : dimensions d) (hu : Quiet (phase d a) u)
    (hv : Quiet (phase d a) v) {i : Port X}
    (h : idle (wiring b) (active (phase d a) u v) i) :
    idle (wiring b) (active (phase d (reverseHeights d a)) (-v) (-u)) i := by
  intro e he s
  have k := (reflect_active hd hu hv (mirror e)).mp (by rwa [mirror_sq])
  rw [← mirror_node b e]
  exact h (mirror e) k s

theorem step_mirror (hd : dimensions d) (ha : short b a)
    (hu : Quiet (phase d a) u) (hv : Quiet (phase d a) v)
    (h : u ≤ v) (l : v ≤ u+step)
    (hp : Solves b (reverseHeights d a) t p) (ht : t ≤ -v) :
    p (-u) = wash (wiring b) (active (phase d a) u v) (p (-v)) := by
  obtain ⟨f,g⟩ := hp (-v) (-u) ht (by linarith) (by linarith)
  refine wash_unique ((ha.spacing hd).active_matching l) ?_
    (fun i hi => g _ (idle_mirror hd hu hv hi))
  intro e he s
  have a' := f (mirror e) ((reflect_active hd hu hv e).mpr he) s
  have y (x : Coeff X) (e : Links X d) :
      Stats.average (wiring b) e x = (1/2:ℝ)*(x (node (wiring b) e false)+x (node (wiring b) e true)) :=
    rfl
  simpa only [y,mirror_node] using a'

end PureHeat.Response
