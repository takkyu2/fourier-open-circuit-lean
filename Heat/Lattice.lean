module

public import Heat.Schedule

/-! One- and two-dimensional clocks. No ordering of simultaneous, disjoint events. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Gate

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}

theorem slot_lt (e : Links X d) : slot e < 2*d := by
  unfold slot
  split <;> omega

theorem slot_inj {e f : Links X d} (h : slot e = slot f) : e.2 = f.2 := by
  rcases e with ⟨x,i,k⟩
  rcases f with ⟨y,j,l⟩
  cases k <;> cases l <;> simp [slot] at * <;> omega

theorem short.toHead (ha : short b a) (e : Links X d) :
    |a ((wiring b).dst e) - a e.1| < 1/64 := by
  simp only [wiring]
  split
  · exact ha _ _
  · norm_num

theorem short.near (ha : short b a) {e f : Links X d}
    (h : (wiring b).src e = (wiring b).src f ∨ (wiring b).dst e = (wiring b).dst f) :
    |a e.1 - a f.1| < 1/32 := by
  rcases h with h|h
  · change e.1 = f.1 at h
    rw [h]; norm_num
  · have A := abs_lt.mp (ha.toHead e)
    have B := abs_lt.mp (ha.toHead f)
    rw [h] at A
    rw [abs_lt]; constructor <;> linarith

theorem period_inj (d : ℕ) {i j : ℕ} {m n : ℤ} (hi : i < 2*d) (hj : j < 2*d)
    (h : (i:ℤ) + 2*d*m = j + 2*d*n) : i = j ∧ m = n := by
  rcases lt_trichotomy m n with h'|h'|h'
  · have hD : (0 : ℤ) ≤ 2*d := by positivity
    have h₁ := mul_le_mul_of_nonneg_left (show m+1 ≤ n by omega) hD
    rw [mul_add,mul_one] at h₁
    omega
  · subst n; exact ⟨by omega,rfl⟩
  · have hD : (0 : ℤ) ≤ 2*d := by positivity
    have h₁ := mul_le_mul_of_nonneg_left (show n+1 ≤ m by omega) hD
    rw [mul_add,mul_one] at h₁
    omega

theorem short.spacing (hd : dimensions d) (ha : short b a) :
    Spaced (wiring b) (phase d a) := by
  intro e f hef m n h
  have near := abs_lt.mp (ha.near hef)
  have bnd := abs_le.mp h
  have delta : |((slot e : ℤ) + 2*d*m) - (slot f + 2*d*n)| < (1:ℤ) := by
    suffices H : |((slot e : ℝ) + 2*d*m) - (slot f + 2*d*n)| < (1:ℝ) by exact_mod_cast H
    unfold phase step at bnd
    rw [abs_lt]
    rcases hd with rfl | rfl <;> norm_num at bnd ⊢ <;> constructor <;> linarith
  rw [abs_lt] at delta
  have ⟨es,em⟩ := period_inj d (m := m) (n := n) (slot_lt e) (slot_lt f) (by omega)
  refine ⟨?_,em⟩
  have eq := slot_inj es
  refine Prod.ext ?_ eq
  rcases hef with h|h
  · exact h
  · simp only [wiring,eq] at h
    split at h
    · exact (b _).injective h
    · exact h

theorem complete (hd : dimensions d) (ha : short b a) {s : PhaseSpace X d} (h : safe s) :
    Complete b a s := by
  have hs := ha.spacing hd
  refine ⟨?_,fun t => ?_⟩
  · unfold orbit sectionAt; rw [hs.zero]
  have ht : safe (orbit b a 0 t s) := hs.safe t (0,s) h
  have hj (u) : orbit b a 0 (t+u) s = orbit b a t u (orbit b a 0 t s) := by
    unfold orbit; rw [hs.sections,zero_add]
  refine ⟨fun e _ => ⟨fun _ => (ht.edge _ e).regular,
    fun _ => (ht.edge _ e).flip_clean.regular⟩,fun u => (hj u).symm,?_⟩
  intro u hu
  rw [hj]
  unfold orbit sectionAt
  rw [hs.small hu]
  rfl

theorem complete_ae [Countable X] (hd : dimensions d) {T : X → ℝ} (ht : ∀ i, 0 < T i) :
    ∀ᵐ s ∂sectionLaw (Links X d) T, ∀ a, short b a → Complete b a s := by
  filter_upwards [ae_safe ht] with s hs
  exact fun _ ha => complete hd ha hs

theorem complete_reweighted [Countable X] (hd : dimensions d) {T : X → ℝ}
    (ht : ∀ i, 0 < T i) (W : PhaseSpace X d → ENNReal) :
    ∀ᵐ s ∂(sectionLaw (Links X d) T).withDensity W, ∀ a, short b a → Complete b a s :=
  (withDensity_absolutelyContinuous _ _).ae_le (complete_ae hd ht)

theorem complete_volume {L : Fin d → ℕ} (hd : dimensions d) (hL : ∀ i, 3 ≤ L i) {T : Torus L → ℝ}
    (ht : ∀ i, 0 < T i) (W : PhaseSpace (Torus L) d → ENNReal) :
    ∀ᵐ s ∂(sectionLaw (Links (Torus L) d) T).withDensity W,
      ∀ a, short (periodic L) a → Complete (periodic L) a s := by
  have : ∀ i, NeZero (L i) := fun i => ⟨by have := hL i; omega⟩
  exact complete_reweighted hd ht W

theorem complete_infinite (hd : dimensions d) {T : Sites d → ℝ}
    (ht : ∀ i, 0 < T i) (W : PhaseSpace (Sites d) d → ENNReal) :
    ∀ᵐ s ∂(sectionLaw (Links (Sites d) d) T).withDensity W,
      ∀ a, short (axes d) a → Complete (axes d) a s :=
  complete_reweighted hd ht W

end PureHeat.Lattice
