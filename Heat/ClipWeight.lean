module

public import Heat.LocalWeight

/-! A positive lower limit for a normalized local perturbation without exponential moment assumptions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

open Charges (Lift Wire Gas Edge uniformTime)
open Band Gate
variable {o : Place d} {e : Edge d}

variable {z : Input d}

variable {y : Row d} {S : Events d} {F : Gate.State → Gate.State}

variable {q : ℝ} {p : Place d → ℝ}

open Charges (Sector actualLaw Actual)


variable {D H : Finset (Sites d)} {m U R B : ℝ}
open Charges (Reads)

open Stats
variable {f h : Notice d}

open Gibbs
variable {P : Temperature d} {c : ℝ}

def clip (s : ℝ) := Real.exp (min s 0)
def tiltRead (h f : Notice d) : Notice d := fun l i z => clip (h l i z) * f l i z

theorem clip_range (s : ℝ) : clip s ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (min_le_right ..)⟩

theorem clip_cont : Continuous clip := by unfold clip;fun_prop

theorem clip_le (s t : ℝ) : |clip s * t| ≤ |t| := by
  rw [abs_mul,abs_of_pos (clip_range s).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (clip_range s).2

theorem clip_weight {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {v : Ω → ℝ}
    (m : Measurable v) : Weight μ (fun z => clip (v z)) :=
  ⟨clip_cont.measurable.comp m,fun _ => (clip_range _).1,ae_of_all _ fun _ => (clip_range _).2⟩

theorem Nearby.weighted (p : Nearby U f) (q : Nearby U h) : Nearby U (tiltRead h f) := by
  have m l i : Measurable (tiltRead h f l i) :=
    (clip_cont.measurable.comp (q.meas l i)).mul (p.meas l i)
  refine ⟨m,?_,fun x => (p.bound x).controls
    (fun o r z _ => clip_le (prepare (see h) o r z) _),?_,?_⟩
  · intro l i
    apply (p.lp l i).mono (m l i).aestronglyMeasurable
    filter_upwards with x
    exact clip_le _ _
  · intro x
    filter_upwards [p.converges x,q.converges x] with r a b z hz
    obtain ⟨_,k⟩ := a z hz
    obtain ⟨_,j⟩ := b z hz
    exact ⟨_,((clip_cont.tendsto _).comp j).mul k⟩
  filter_upwards [p.near,q.near] with D a b o y w k
  simp only [tiltRead,a o y w k,b o y w k]

theorem clip_lower (s M : ℝ) : Real.exp (-M)*(M-s*s) ≤ clip s := by
  have k : M-s*s ≤ min s 0 + M + 1 := by
    rcases le_total s 0 with h|h
    · rw [min_eq_left h];nlinarith [sq_nonneg (s+1/2)]
    rw [min_eq_right h];nlinarith
  refine (mul_le_mul_of_nonneg_left (k.trans (Real.add_one_le_exp _))
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show -M + (min s 0 + M) = min s 0 by ring]
  rfl


theorem clip_mean [NeZero d] (ht : 0 < U) (p : Nearby U f) :
    ∃ a > 0, Tendsto (fun l => avg (baseLaw U l) (fun x => clip (f l 0 x))) (volumes d) (𝓝 a) := by
  obtain ⟨a,k⟩ := ((near_const ht 1).weighted p).mean ht
  unfold tiltRead at k
  simp only [mul_one] at k
  refine ⟨a,?_,k⟩
  obtain ⟨b,h⟩ := p.limit p ht
  let M := b+1
  have z := (h.const_sub M).const_mul (Real.exp (-M))
  have j : Real.exp (-M) * (M-b) ≤ a := by
    apply le_of_tendsto_of_tendsto z k
    filter_upwards with l
    have := base_prob ht l
    have i := (p.lp l 0).integrable_mul (p.lp l 0)
    have q := integral_mono (((integrable_const M).sub i).const_mul (Real.exp (-M)))
      (clip_weight (baseLaw U l) (p.meas l 0)).int (fun x => clip_lower (f l 0 x) M)
    simp only [Pi.sub_apply] at q
    rw [integral_const_mul,integral_sub (integrable_const M) i,integral_const] at q
    simpa [Measure.real,avg,cov] using q
  apply lt_of_lt_of_le _ j
  rw [show M-b=1 by unfold M;ring,mul_one]
  exact Real.exp_pos _

end PureHeat.Spatial
