module

public import Heat.ThermalRatio
public import Heat.RawSamples

/-! Integrable domination by the exponential of all raw momenta on a fixed set of sites. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open Charges (Edge Lift Gas Wire tickMod)
variable {d : ℕ} {l : Size d} {b T m U t r u : ℝ} {ν : ProbabilityMeasure (PL.Relative d)}
  {K J : Finset (Sites d)}

open PL
open Charges (uniformTime watch)
open Spatial (restrictGas index backLink stream_inj index_inj back_inj)

open Charges (Fits fits_large GasArray)
variable {P : Sites d → ℝ}

open Gibbs
open Spatial (baseLaw)
variable {D : Finset (Sites d)}

def raw (D : Finset (Sites d)) (z : Paint d) :=
  ∑ v ∈ D, (z.2.1.1 v + z.2.1.2 v)
def cap (b U : ℝ) (D : Finset (Sites d)) (z : Paint d) :=
  Real.exp ((1/b-1/U)*raw D z)

theorem cap_meas (b U : ℝ) (D : Finset (Sites d)) : Measurable (cap b U D) := by
  unfold cap raw
  fun_prop

theorem inject (h : Fits D l) : Set.InjOn (reduce l) ↑D := by
  intro i p j q a
  rw [← h i p,← h j q,a]

theorem sum_raw (h : Fits D l) (z : Paint d) :
    raw D z = ∑ i ∈ D.image (reduce l), ((restrictGas (watch l 0) z.2).1.1 i +
      (restrictGas (watch l 0) z.2).1.2 i) := by
  rw [sum_image (inject h)]
  apply sum_congr rfl;intro v p
  change _ = z.2.1.1 (reprSite l (reduce l v-0)) + z.2.1.2 (reprSite l (reduce l v-0))
  rw [sub_zero,h v p]

theorem cap_integrable (hd : dimensions d) (hb : 0 < b) (h : b ≤ U)
    (D : Finset (Sites d)) : Integrable (cap b U D) (extras b d) := by
  have := extras_prob hb d
  obtain ⟨l,k⟩ := (fits_large D).exists
  have q := inset_mp hb l
  have p : MeasurePreserving Prod.snd ((angles l).prod (extras b d)) (extras b d) :=
    measurePreserving_snd
  have v := fuel_integrable hd hb h l
  apply (p.integrable_comp (cap_meas b U D).aestronglyMeasurable).mp
  refine ((q.integrable_comp v.1).mpr v).mono'
    ((cap_meas b U D).comp p.measurable).aestronglyMeasurable ?_
  filter_upwards [q.quasiMeasurePreserving.ae (Spatial.plus_base hb l)] with z a
  rw [Function.comp_apply,cap,Real.norm_of_nonneg (Real.exp_pos _).le,sum_raw k]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => add_nonneg (a.1 i) (a.2 i))
    (sub_nonneg.mpr (one_div_le_one_div_of_le hb h)))

end PureHeat.Bulk
