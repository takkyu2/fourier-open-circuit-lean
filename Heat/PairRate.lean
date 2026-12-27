module

public import Heat.GraphSwap

/-! Conservation of a weighted rate between any two ports. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

def Rate (T : ℝ) (F : Config X E → ℝ) (i j : Port X) :=
  ∀ H, Ray H → Avoid i j H → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    s * read T F (fun z => H z * wave s (z i)) -
    t * read T F (fun z => H z * wave t (z j)) =
    (s-t) * read T F (fun z => H z * wave s (z i) * wave t (z j))

theorem Balanced.rate [Countable X] [Countable E] (c : Balanced T w F) (e : E) :
    Rate T F (A w e) (B w e) := by
  intro H y r s t u v
  have q := (c.test y r).skew_zero c.temp u v
  have p := c.toWeight.ray (y.place (A w e) u)
  have b := c.toWeight.ray (y.place (B w e) v)
  have l := c.toWeight.ray ((y.place (A w e) u).place (B w e) v)
  unfold read
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub (p.const_mul s) (b.const_mul t),← sub_eq_zero]
  erw [← integral_sub ((p.const_mul s).sub (b.const_mul t)) (l.const_mul (s-t)),← q]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have a : (w.get x e).1 = (flat x (A w e),flat x (B w e)) := rfl
  simp only [skew,ramp,a,Pi.sub_apply]
  ring

theorem Rate.move {σ : Equiv.Perm (Port X)} (h : Rate T F i j) (u : Unchanged T F σ) :
    Rate T F (σ.symm i) (σ.symm j) := by
  intro H y r s t a b
  have g : Avoid i j (fun z => H (z ∘ σ)) := by
    intro x z p
    refine r _ _ fun k e f => p _ ?_ ?_
    · exact fun q => e (by rw [← q,Equiv.symm_apply_apply])
    · exact fun q => f (by rw [← q,Equiv.symm_apply_apply])
  have k := h _ (y.rename σ) g s t a b
  rw [← u _ (y.place _ a),← u _ (y.place _ b),← u _ ((y.place _ a).place _ b)]
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  exact k

end PureHeat.Ergodic
