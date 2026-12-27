module

public import Heat.Resample
public import Heat.OneTape

/-! An upper bound tested against any single-coordinate cancellation. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open Gate Wiring Clock Classical Circuit
variable {X E I : Type*} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {r t u : ℝ}
  {T B C K : ℝ} {q : ℝ} {b : Bool} {g f : Config X E → ℝ}

def Restricted (B : ℝ) (g : Config X E → ℝ) :=
  ∀ x, safe x → |g x| ≤ B

structure Residue (b : Bool) (B : ℝ) (g : Config X E → ℝ) : Prop where
  meas : Measurable g
  size : Restricted B g
  cancels : ∃ e : E, ∀ x, safe x → (∫ q, g (put b e x q) ∂coin) = 0

/-- Uniform modulus with respect to any one of the internal coordinates. -/
def Gentle (K : ℝ) (f : Config X E → ℝ) :=
  ∀ b e x y r, Close e r (face b x) (face b y) → |f x-f y| ≤ K*r

variable [Countable X] [Countable E]

theorem Restricted.lp (h : Restricted B g) (hg : Measurable g) (ht : 0 < T) :
    MemLp g 2 (eqLaw X E T) := by
  have := prob_eq X E ht
  exact bounded_lp hg ((ae_safe fun _ => ht).mono h)

theorem Residue.lp (h : Residue b B g) (ht : 0 < T) :
    MemLp g 2 (eqLaw X E T) := h.size.lp h.meas ht

theorem Residue.bound (h : Residue b B g) (ht : 0 < T) (mf : Measurable f)
    (lf : MemLp f 2 (eqLaw X E T)) (hc : 0 ≤ C)
    (osc : ∀ e x q, safe x → ready q → |f x - f (put b e x q)| ≤ C) :
    |cov (eqLaw X E T) f g| ≤ C*B := by
  have := prob_eq X E ht
  obtain ⟨e,k⟩ := h.cancels
  refine resample_bound (R:=put b e) (put_mp ht b e) mf lf h.meas
    ((ae_safe fun _ => ht).mono k) ((ae_safe fun _ => ht).mono h.size) hc ?_
  filter_upwards [ae_safe fun _ => ht] with x hx
  filter_upwards [ae_seed] with v hv
  rw [abs_sub_comm]
  exact osc e x v hx hv

variable [Fintype I] {F : I → Config X E → ℝ}

structure Packet (b : Bool) (B C : ℝ) (g : I → Config X E → ℝ) : Prop where
  terms : ∀ i, Residue b B (g i)
  nn : 0 ≤ C
  osc : ∀ e x q, safe x → ready q → |totalOf g x - totalOf g (put b e x q)| ≤ C

omit [Countable X] [Countable E] in
theorem Packet.meas (h : Packet b B C F) : Measurable (totalOf F) :=
  Finset.measurable_fun_sum _ fun i _ => (h.terms i).meas

theorem Packet.lp (h : Packet b B C F) (ht : 0 < T) :
    MemLp (totalOf F) 2 (eqLaw X E T) :=
  memLp_finsetSum univ fun i _ => (h.terms i).lp ht

theorem packet_bound (h : ∀ i, Residue b B (F i)) (ht : 0 < T) (mf : Measurable f)
    (lf : MemLp f 2 (eqLaw X E T)) (hc : 0 ≤ C)
    (osc : ∀ e x q, safe x → ready q → |f x - f (put b e x q)| ≤ C) :
    |cov (eqLaw X E T) f (totalOf F)| ≤ Fintype.card I * (C*B) := by
  unfold totalOf
  rw [cov_sum_right univ lf (fun i _ => (h i).lp ht)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=univ) fun i _ => (h i).bound ht mf lf hc osc

theorem Packet.ms_le (h : Packet b B C F) (ht : 0 < T) :
    ms (eqLaw X E T) (totalOf F) ≤ Fintype.card I * (C*B) := by
  rw [← cov_self]
  exact (le_abs_self _).trans (packet_bound h.terms ht h.meas (h.lp ht) h.nn h.osc)

theorem Packet.shift_bound (h : Packet b B C F) (ht : 0 < T) (hs : Spaced w a)
    (hf : Gentle K f) (mf : Measurable f) (lf : MemLp f 2 (eqLaw X E T))
    (hk : 0 ≤ K) (t : ℝ) (n : ℕ) :
    |cov (eqLaw X E T) (fun z => f (route w a t (along b t n) z)) (totalOf F)| ≤
      Fintype.card I * (K*(1/2)^n*B) := by
  have p := hs.mp ht t (along b t n)
  refine packet_bound h.terms ht (mf.comp p.measurable) (lf.comp_measurePreserving p)
    (by positivity) ?_
  intro e x q g u
  exact hf b e _ _ _ (put_route hs b e t n g u)

end PureHeat.Charges
