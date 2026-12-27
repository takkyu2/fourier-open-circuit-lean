module

public import Heat.RawAngular

/-! The bounded probes form an algebra. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL.Probe


open PureHeat.Lattice
variable {d : ℕ}

def scalar (d : ℕ) (c : ℝ) : Probe d where
  read _ _ _ := c
  cont _ _ := continuous_const
  bound := |c|
  pos := abs_nonneg _
  small _ _ _ := le_rfl
  covariant _ _ _ _ := rfl
  variation b x y := by
    simp only [sub_self,abs_zero,sum_const_zero]
    exact mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  defect _ x := by
    simp only [sub_self,abs_zero,sum_const_zero]
    exact mul_nonneg (abs_nonneg _) (count_pos _)

theorem combine_bound {X : Type} [Fintype X] {a b c : X → ℝ} {p q L M D : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : ∑ i, a i ≤ L*D) (hb : ∑ i, b i ≤ M*D)
    (h : ∀ i, c i ≤ p*a i+q*b i) : ∑ i, c i ≤ (p*L+q*M)*D := by
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_mul,mul_assoc,mul_assoc q]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hp) (mul_le_mul_of_nonneg_left hb hq)

def combine (f g : Probe d) (φ : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry φ))
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h0 : φ 0 0 = 0)
    (h : ∀ a b c e, |a| ≤ f.bound → |e| ≤ g.bound →
      |φ a b-φ c e| ≤ p*|a-c|+q*|b-e|) : Probe d where
  read v i x := φ (f.read v i x) (g.read v i x)
  cont v i := hc.comp ((f.cont v i).prodMk (g.cont v i))
  bound := p*f.bound+q*g.bound
  pos := add_nonneg (mul_nonneg hp f.pos) (mul_nonneg hq g.pos)
  small v i x := by
    have k := h _ (g.read v i x) 0 0 (f.small v i x) (by simpa using g.pos)
    rw [h0,sub_zero,sub_zero,sub_zero] at k
    exact k.trans (add_le_add (mul_le_mul_of_nonneg_left (f.small ..) hp)
      (mul_le_mul_of_nonneg_left (g.small ..) hq))
  covariant w e i y := by rw [f.covariant w e,g.covariant w e]
  variation b x y := combine_bound hp hq (f.variation b x y) (g.variation b x y)
    (fun i => h _ _ _ _ (f.small b i x) (g.small b i y))
  defect m x := combine_bound hp hq (f.defect m x) (g.defect m x)
    (fun i => h _ _ _ _ (f.small _ i x) (g.small _ i x))

def plus (f g : Probe d) : Probe d :=
  combine f g (· + ·) (by unfold Function.uncurry;fun_prop) 1 1 zero_le_one
    zero_le_one (zero_add _) fun a b c e _ _ => by
    rw [add_sub_add_comm,one_mul,one_mul]
    exact abs_add_le ..

def times (f g : Probe d) : Probe d :=
  combine f g (· * ·) (by unfold Function.uncurry;fun_prop) g.bound f.bound g.pos f.pos
    (zero_mul _) fun a b c e ha he => by
      rw [show a*b-c*e = e*(a-c)+a*(b-e) by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right he (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))

end PureHeat.PL.Probe
