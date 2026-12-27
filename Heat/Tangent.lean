module

public import Heat.Adjoin

/-! The redistribution equation for two independent Laplace parameters in a local test. -/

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

def lap (hs : 0 ≤ s) : Letter := ⟨wave s, wave_cont _, fun _ hx =>
  (abs_of_nonneg (wave_range hs hx.le).1).trans_le (wave_range hs hx.le).2⟩

def rise (hs : 0 ≤ s) : Letter := ⟨ramp s, ramp_cont _, fun _ hx =>
  (abs_of_nonneg (ramp_range hs hx.le).1).trans_le (ramp_range hs hx.le).2⟩

theorem coupled_skew (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d)
    (j : Edge d) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    coupled R J φ j (skew s t) =
      s • coupled R J φ j (duplex (lap hs) (rise ht)) +
      (-t) • coupled R J φ j (duplex (rise hs) (lap ht)) := by
  funext l x
  simp only [coupled,transfer,attach,marked,totalOf,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [duplex,lap,rise,skew]
  ring

theorem Invariant.move_skew (h : Invariant T X) (M : ℝ) (r : Away J j) (φ : Alphabet d)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : Movable T X M J φ j (skew s t) := by
  intro R m v
  rw [coupled_skew _ _ _ _ hs ht]
  have f := h.duplex M r φ (lap hs) (rise ht) R m v
  have g := h.duplex M r φ (rise hs) (lap ht) R m v
  have p := m.coupled h.temp r φ (duplex_probe (lap hs) (rise ht))
  have q := m.coupled h.temp r φ (duplex_probe (rise hs) (lap ht))
  exact (f.mul s).plus (g.mul (-t)) h.square ((p.read h.dim h.temp v).mul s)
    (p.mul s) ((q.read h.dim h.temp v).mul (-t)) (q.mul (-t))

theorem coupled_null (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d)
    (j : Edge d) : coupled R J φ j (fun _ => 0) = 0 := by
  funext l x
  simp [coupled,transfer,attach,totalOf,marked]

theorem Invariant.tangent (h : Invariant T X) (w : Minor M R) (r : Away J j)
    (φ : Alphabet d) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Invisible T X (coupled R J φ j (skew s t)) := by
  have z : Movable T X M J φ j (fun _ => 0) := by
    intro V _ u;rw [coupled_null];exact Same.refl _ _ _
  have a := h.relate w r (skew_probe hs ht) Probe.zero (skew_access hs ht)
    (h.move_skew M r φ hs ht) z
  rw [coupled_null] at a
  exact a.out (invisible_zero _ _)

end PureHeat.Charges
