module

public import Heat.LinearForm
public import Heat.GradientCost

/-! Averaging translated coefficients instead of moving the tested momentum. -/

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

def additions (R : Weights d) (r : Fin N → Sites d) : Weights d :=
  fun l i z => ∑ n, R l (i-reduce l (r n)) z

theorem Minor.additions (w : Minor M R) (r : Fin N → Sites d) :
    Minor (N*M) (Charges.additions R r) := by
  have := w.nn
  refine ⟨by positivity,fun l i => Finset.measurable_fun_sum _ (fun n _ => w.meas _ _),?_⟩
  intro l i z
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    (sum_le_sum (s:=univ) fun n _ => w.size l (i-reduce l (r n)) z)

theorem simple_reindex (R : Weights d) (r : Sites d) (b : Bool)
    (f : ℝ → ℝ) (l : Size d) (x : Box l) :
    simple R (b,r) f l x =
    ∑ i, R l (i-reduce l r) x.1 * f (value (loc (b,0) l i) x.2) := by
  refine Fintype.sum_equiv (Equiv.addRight (reduce l r)) _ _ fun i => ?_
  have e : loc (b,0) l (i+reduce l r) = loc (b,r) l i := by
    have k : reduce l 0 = 0 := by ext; simp [reduce]
    simp only [loc,Reply.projectPort,PL.recenter,k,add_zero,add_comm]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,e]

theorem simple_additions (R : Weights d) (r : Fin N → Sites d)
    (b : Bool) (f : ℝ → ℝ) :
    (∑ n, simple R (b,r n) f) = simple (additions R r) (b,0) f := by
  funext l x
  simp only [Finset.sum_apply]
  conv =>
    lhs
    arg 2
    ext n
    rw [simple_reindex]
  rw [sum_comm,simple]
  simp only [additions,sum_mul]

theorem Minor.fluct_bound (w : Minor M R) (ht : 0 < T) (g : ZeroMean T f)
    (a : Idx d) (l : Size d)
    (p : ∀ i, ms (base l) (R l i) ≤ B) :
    sqV T (Charges.simple R a f l) ≤ B * ms (Gate.law T) f := by
  rw [sqV_fiber ht (g.sq ht w a l),div_le_iff₀ (vol_pos l),mul_comm _ (volumeOf l),
    ← mul_assoc]
  change (∫ z, ms (law T l) (fiber (Charges.simple R a f l) z) ∂base l) ≤ _
  simp_rw [g.fiber_ms ht]
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (ms_pos _ _)
  rw [integral_finsetSum univ (f:=fun i z => R l i z ^ 2) (fun i _ =>
    (bounded_lp (w.meas l i) (ae_of_all _ (w.size l i))).integrable_sq)]
  simpa only [sum_const,nsmul_eq_mul,volumeOf,card_univ,ms] using
    (sum_le_sum (s:=univ) fun i _ => p i)


/-- Block second moments of a fixed environment coefficient, independently of the gas. -/
def Disperses (R : Weights d) :=
  ∃ B, ∀ N : ℕ, 0 < N → ∃ r : Fin N → Sites d, ∀ᶠ l in volumes d, ∀ i,
    ms (base l) (additions R r l i) ≤ N * B

theorem Invariant.disperse (h : Invariant T X) (m : Minor M R) (p : Disperses R)
    (g : Centered T v) (a : Idx d) :
    Invisible T X (Charges.simple R a v.eval) := by
  apply h.null
  intro δ k
  obtain ⟨B,z⟩ := p
  obtain ⟨N,n,q⟩ := big_enough (B * ms (Gate.law T) v.eval) k
  obtain ⟨r,c⟩ := z N n
  let f := fun j => Charges.simple R (a.1,r j) v.eval
  have y (j) : InL2 T (f j) := m.simple h.temp _ _
  refine ⟨ave f,Same.ave n h.square (m.simple h.temp a v) y
    (fun j => h.simple m _ _ _),?_⟩
  filter_upwards [InL2.ave y,c] with l t w
  refine ⟨t,(sq_ave T n l ?_).trans q⟩
  unfold f
  rw [simple_additions,← mul_assoc]
  exact (m.additions r).fluct_bound h.temp (g.zeroMean h.temp) _ l w

end PureHeat.Charges
