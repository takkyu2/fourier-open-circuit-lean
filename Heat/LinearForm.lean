module

public import Heat.DifferenceQuotient

/-! Every single Laplace pairing is determined by the centered momentum. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {v w : Letter} {f g : ℝ → ℝ}

theorem Invariant.linear_form (h : Invariant T X) (m : Minor M R) (a c : Idx d) (p : 0 < s) :
    Same T X (Charges.simple R a (lin T)) ((betaLap T s)⁻¹ • Charges.lone R T s c) := by
  apply h.closure
  intro δ k
  have b := (diffq_ms h.temp).const_mul (M^2)
  rw [mul_zero] at b
  obtain ⟨u,e,q⟩ := (eventually_mem_nhdsWithin.and (b.eventually (gt_mem_nhds k))).exists
  have z := diffq_mean h.temp e
  have y := lin_mean h.temp
  refine ⟨Charges.simple R a (diffq T u),?_,?_⟩
  · have r := (h.proportion m a c (le_of_lt e) p).mul (betaLap T u)⁻¹
    have hn : betaLap T u ≠ 0 := by
      have := h.temp
      have ku : 0 < u := e
      unfold betaLap
      exact div_ne_zero (neg_ne_zero.mpr ku.ne') (by positivity)
    rw [smul_smul,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hn,one_mul] at r
    unfold diffq
    rw [simple_scale]
    exact r
  · refine Eventually.of_forall fun l => ⟨y.sq h.temp m a l,z.sq h.temp m a l,?_⟩
    have r := (z.minus y h.temp).budget h.temp m a l
    rw [simple_minus] at r
    exact r.trans (le_of_lt q)

theorem Invariant.identify (h : Invariant T X) (m : Minor M R) (a c : Idx d) (p : 0 < s) :
    Same T X (Charges.lone R T s c) (betaLap T s • Charges.simple R a (lin T)) := by
  have z := (h.linear_form m a c p).symm.mul (betaLap T s)
  have t := h.temp
  have k : betaLap T s ≠ 0 := div_ne_zero (neg_ne_zero.mpr p.ne') (by positivity)
  rwa [smul_smul,mul_inv_cancel₀ k,one_smul] at z

theorem Invariant.linear_swap (h : Invariant T X) (m : Minor M R) (a c : Idx d) :
    Same T X (Charges.simple R a (lin T)) (Charges.simple R c (lin T)) :=
  (h.linear_form m a c one_pos).trans (h.linear_form m c c one_pos).symm

end PureHeat.Charges
