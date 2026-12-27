module

public import Heat.Lone

/-! A single susceptibility determines all the one-point Laplace pairings. -/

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

theorem skew_gap (ht : 0 < T) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (R : Weights d) (j : Edge d) (x : Box l) :
    rate T s u * lone R T s (left j) l x - rate T u s * lone R T u (right j) l x =
    coupled R ∅ (vacant d) j (skew s u) l x -
      (u-s) * jointTest R j (fluctLap ht hs) (fluctLap ht hu) l x := by
  simp only [lone,simple,jointTest,coupled,transfer,attach,marked,totalOf,script,prod_empty,
    mul_one,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [skew_center ht hs hu,loc_left,loc_right]
  simp only [duplex,fluctLap,look,Wiring.get,value,Stats.pick,Stats.A,Stats.B,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem Invariant.rates (h : Invariant T X) (m : Minor M R) (j : Edge d)
    (p : 0 ≤ s) (q : 0 ≤ u) :
    Same T X (rate T s u • Charges.lone R T s (left j))
      (rate T u s • Charges.lone R T u (right j)) := by
  have r := away_nil j
  have a := h.tangent m r (vacant d) p q
  have b := h.joint_zero m j (lap_center h.temp p) (lap_center h.temp q)
  refine Same.of_errors h a (b.mul (u-s)) ?_
  filter_upwards [(m.lone h.temp p (left j)).mul (rate T s u),
    (m.lone h.temp q (right j)).mul (rate T u s),m.coupled h.temp r (vacant d) (skew_probe p q),
    (m.coupled h.temp r (vacant d)
      (duplex_probe (fluctLap h.temp p) (fluctLap h.temp q))).mul (u-s)]
    with l d₁ d₂ d₃ d₄
  exact ⟨d₁,d₂,d₃,d₄,skew_gap h.temp p q R j⟩

theorem Invariant.proportion (h : Invariant T X) (m : Minor M R) (a c : Idx d)
    (p : 0 ≤ s) (q : 0 < u) :
    Same T X (Charges.lone R T s a) ((betaLap T s / betaLap T u) • Charges.lone R T u c) := by
  let j : Edge d := (0,(direction h.dim).some,false)
  have e := ((h.lone m p a (left j)).mul (rate T s u)).trans ((h.rates m j p q.le).trans
    ((h.lone m q.le (right j) c).mul (rate T u s)))
  have e' := e.mul (rate T s u)⁻¹
  have b : 0 < rate T s u := by have := h.temp; unfold rate;positivity
  rw [smul_smul,inv_mul_cancel₀ b.ne',one_smul,smul_smul,← div_eq_inv_mul,
    rate_ratio h.temp p q] at e'
  exact e'

end PureHeat.Charges
