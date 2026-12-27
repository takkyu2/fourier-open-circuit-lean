module

public import Heat.ReverseTime

/-! Transpose of the full asynchronous evolution, including cuts exactly at a return. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs PureHeat.Lattice Classical
variable {X E : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r z : ℝ} {p q : ℝ → Coeff X}

variable [Fintype X]

theorem pair_step (hd : dimensions d) (ha : short b a)
    (hp : Solves b (reverseHeights d a) t p) (hq : Solves b a r q)
    (hu : Quiet (phase d a) u) (hv : Quiet (phase d a) v)
    (h : u ≤ v) (l : v ≤ u+step) (ht : t ≤ -v) (hr : r ≤ u) :
    pairing (p (-v)) (q v) = pairing (p (-u)) (q u) := by
  have hm := (ha.spacing hd).active_matching l
  obtain ⟨f,g⟩ := hq u v hr h l
  rw [step_mirror hd ha hu hv h l hp ht,wash_unique hm f g,wash_self hm]

theorem pair_interval (hd : dimensions d) (ha : short b a)
    (hp : Solves b (reverseHeights d a) t p) (hq : Solves b a r q)
    (hu : Quiet (phase d a) u) (hv : Quiet (phase d a) v)
    (h : u ≤ v) (ht : t ≤ -v) (hr : r ≤ u) :
    pairing (p (-v)) (q v) = pairing (p (-u)) (q u) := by
  have s := step_pos
  obtain ⟨N,hN⟩ := exists_nat_gt ((v-u)/(step/4))
  rw [div_lt_iff₀ (by positivity : 0 < step/4)] at hN
  induction N generalizing u with
  | zero => push_cast at hN; linarith
  | succ n ih =>
    by_cases l : v ≤ u+step
    · exact pair_step hd ha hp hq hu hv h l ht hr
    obtain ⟨x,hx,hq'⟩ := quiet_between (phase d a) (show u+step/4 < u+step/2 by linarith)
    push_cast at hN
    have ux : u ≤ x := by linarith [hx.1]
    have xv : x ≤ v := by linarith [hx.2]
    refine (ih hq' xv (hr.trans ux) (by linarith [hx.1])).trans
      (pair_step hd ha hp hq hu hq' ux (by linarith [hx.2]) (by linarith) hr)

def atom (i : Port X) : Coeff X := fun j => if j=i then 1 else 0

theorem pair_atom (i : Port X) (f : Coeff X) : pairing f (atom i) = f i := by
  simp [pairing,atom]

theorem quiet_pair (hd : dimensions d) (ha : short b a)
    (hq : Solves b a u q) (h : u ≤ v) (c : Coeff X)
    (ex : ∀ t, ∃ p, Solves b (reverseHeights d a) t p ∧ p t = c) :
    ∃ t p, Solves b (reverseHeights d a) t p ∧ p t = c ∧
      pairing c (q v) = pairing (p (t+(v-u))) (q u) := by
  have pos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  obtain ⟨δ,⟨g₁,e₁⟩,⟨g₂,e₂⟩,r⟩ :=
    ((right_gap (phase d a) u).and ((right_gap (phase d a) v).and pos)).exists
  have k (t) (ht : u ≤ t) (e : active (phase d a) t (t+δ) = ∅) :
      q (t+δ) = q t := by
    ext i
    apply hq.off ht (by linarith)
    rw [e];intro _ a;exact a.elim
  obtain ⟨p,hp,pk⟩ := ex (-(v+δ))
  have s := pair_interval hd ha hp hq g₁ g₂ (by linarith) le_rfl (by linarith)
  rw [pk,k u le_rfl e₁,k v h e₂] at s
  exact ⟨_,p,hp,pk,by rwa [show -(v+δ)+(v-u) = -(u+δ) by ring]⟩

end PureHeat.Response
