module

public import Heat.ClockContraction

/-! One-period averaging of pairings, with bounds independent of the shape of the volume. -/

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

theorem clock_int (ht : 0 < T) (a : Square T F) (b : Square T G) :
    Integrable (fun t => innerV T F (fun x => G (repaint t x))) uniformTime ∧
    (∫ t, innerV T F (fun x => G (repaint t x)) ∂uniformTime) =
      innerV T F (projectClock G) := by
  have := eq_prob ht l
  let f := fun t x => F x * G (repaint t x)
  have i : Integrable (Function.uncurry f) (uniformTime.prod (equilibrium T l)) :=
    (a.lp.comp_measurePreserving measurePreserving_snd).integrable_mul
      (b.lp.comp_measurePreserving (repaint_joint ht l))
  refine ⟨i.integral_prod_left.div_const _,?_⟩
  simp only [innerV,cov]
  rw [integral_div,integral_integral_swap i]
  simp only [f,integral_const_mul,projectClock]

theorem orbit_budget (ht : 0 < T) (a : Square T F) (b : Square T G)
    (p : sqV T F ≤ B) (q : sqV T G ≤ M) (s : ℝ) :
    |innerV T F (fun x => G (repaint s x))-innerV T F G| ≤
      Real.sqrt (B*M)+Real.sqrt (B*M) := by
  have z (f : Box l → ℝ) (h : Square T f) (r : sqV T f ≤ M) :
      |innerV T F f| ≤ Real.sqrt (B*M) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((schwarz a h).trans (mul_le_mul p r (sqV_pos _ _) ((sqV_pos _ _).trans p)))
  have g := repaint_mp ht l s
  exact (abs_sub _ _).trans (add_le_add (z _ (b.pull g) ((sqV_pull b g).le.trans q)) (z _ b q))

theorem Invariant.period (h : Invariant T X) (p : Bounded T Y)
    (q : ∀ s, Same T X (orbit s Y) Y) : Same T X (Charges.period Y) Y := by
  obtain ⟨B,_,b⟩ := h.bound
  obtain ⟨C,_,c⟩ := p.bound
  let A := Real.sqrt (B*C) + Real.sqrt (B*C)
  let f := fun l s => innerV T (X l) (orbit s Y l)-innerV T (X l) (Y l)
  have z : Tendsto (fun l => ∫ s, f l s ∂uniformTime) (volumes d) (𝓝 (∫ _s, (0:ℝ) ∂uniformTime)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => A)
      ?_ ?_ (integrable_const _) (ae_of_all _ q)
    · filter_upwards [h.square,p.sq] with l u v
      exact ((clock_int h.temp u v).1.sub (integrable_const _)).aestronglyMeasurable
    · filter_upwards [h.square,p.sq,b,c] with l u v r k
      exact ae_of_all _ fun t => by rw [Real.norm_eq_abs];exact orbit_budget h.temp u v r k t
  rw [integral_zero] at z
  refine z.congr' ?_
  filter_upwards [h.square,p.sq] with l u v
  have k := clock_int h.temp u v
  unfold f orbit
  rw [integral_sub k.1 (integrable_const _),k.2]
  simp [Charges.period]

theorem Invariant.environment (h : Invariant T X) (p : Bounded T Y) (q : Environmental Y) :
    Same T X (Charges.period Y) Y := by
  apply h.period p
  intro s
  refine Same.trans (Same.ae h.temp ?_) (h.stationary p (-s))
  exact Eventually.of_forall fun _ _ _ => q _ _ _ _

end PureHeat.Charges
