module

public import Heat.CylinderZero

/-! Compact encoding of all momenta on a countable set. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

/-- Bounded and injective on positive momenta, with an explicit measurable decoder. -/
abbrev Screen (X : Type) := Port X → Set.Icc (0:ℝ) 1

def encode (x : Config X E) : Screen X :=
  fun i => ⟨wave 1 (max 0 (flat x i)),wave_range zero_le_one (le_max_left ..)⟩

def decode (q : Field E) (z : Screen X) : Config X E :=
  ((fun i => -Real.log (z (false,i)),fun i => -Real.log (z (true,i))),q)

@[fun_prop] theorem encode_meas : Measurable (encode (X:=X) (E:=E)) := by
  refine Measurable.of_eval fun i => Measurable.subtype_mk ?_
  change Measurable (fun x : Config X E => wave 1 (max 0 (value i x)))
  fun_prop

@[fun_prop] theorem decode_meas (q : Field E) : Measurable (decode (X:=X) q) := by
  unfold decode;fun_prop

theorem coord_encode {x : Config X E} (p : safe x) (i : Port X) :
    (encode x i : ℝ) = wave 1 (flat x i) := by
  simp [encode,max_eq_right (show 0 ≤ flat x i from (value_positive p i).le)]

theorem decode_encode {x : Config X E} (p : safe x) (q : Field E) :
    decode q (encode x) = (x.1,q) := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) rfl <;>
    simp only [decode,coord_encode p,wave,Real.log_exp,neg_neg,one_mul] <;> rfl

theorem Bare.decode_ae [Countable X] [Countable E]
    (b : Bare T F) (m : Weight T F) :
    ∃ g : Screen X → ℝ, Measurable g ∧ F =ᵐ[eqLaw X E T] (g ∘ encode) := by
  obtain ⟨q,p⟩ := b
  refine ⟨_,m.meas.comp (decode_meas q),?_⟩
  filter_upwards [p,ae_safe (fun _ => m.temp)] with x hx h
  rw [Function.comp_apply,Function.comp_apply,decode_encode h,hx]

end PureHeat.Ergodic
