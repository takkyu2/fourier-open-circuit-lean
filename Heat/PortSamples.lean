module

public import Heat.Balanced
public import Heat.Variance
public import Heat.Resample

/-! Orthogonal centered copies of a single Laplace factor at disjoint ports. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

variable [Countable X] [Countable E]

def sample (s : ℝ) (i : Port X) (x : Config X E) := wave s (value i x)

theorem sample_small (p : 0 < T) (u : 0 ≤ s) (i : Port X) :
    ∀ᵐ x ∂eqLaw X E T, |sample s i x| ≤ 1 :=
  (ae_safe (fun _ => p)).mono fun _ h => (Ray.atPort i u).size h

theorem sample_lp (p : 0 < T) (u : 0 ≤ s) (i : Port X) :
    MemLp (sample s i) 2 (eqLaw X E T) := by
  have := prob_eq X E p
  exact bounded_lp ((wave_cont s).measurable.comp (value_meas i)) (sample_small p u i)

theorem sample_var (p : 0 < T) (u : 0 ≤ s) (i : Port X) :
    var (eqLaw X E T) (sample s i) ≤ 1 := by
  have := prob_eq X E p
  exact (var_le (sample_lp p u i)).trans (by simpa using bounded_ms (sample_small (E:=E) p u i))

theorem sample_orth (p : 0 < T) (u : 0 ≤ s) (h : i ≠ j) :
    cc (eqLaw X E T) (sample s i) (sample s j) = 0 := by
  have := prob_eq X E p
  have := prob p
  have m := (wave_cont s).measurable
  have a (k : Port X) : avg (eqLaw X E T) (sample s k) = ∫ x, wave s x ∂law T :=
    expect_push (port_eval (fun _ => p) k.1 k.2) m
  rw [cc_eq (sample_lp p u _) (sample_lp p u _),a,a,sub_eq_zero]
  refine (expect_push (two_ports (t:=fun _ => T) (E:=E) (fun _ => p)
    (b:=i.1) (c:=j.1) (i:=i.2) (j:=j.2) h)
    (g:=fun z => wave s z.1 * wave s z.2) ((m.comp measurable_fst).mul (m.comp measurable_snd))).trans ?_
  exact integral_prod_mul (wave s) (wave s)

end PureHeat.Ergodic
