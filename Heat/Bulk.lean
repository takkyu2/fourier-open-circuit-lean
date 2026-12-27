module

public import Heat.Angular

/-! Canonical periodic volumes: all cluster responses, liminf and limsup, volume before zero frequency. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Process

/- `Lattice.Size` is defined in Heat.Specification.
Rectangular volumes. No restriction on aspect ratios. -/

variable {d : ℕ} {T : ℝ}

instance prob_angles (R : Size d) : IsProbabilityMeasure (angles R) := torus_prob R.L

def thermo (R : ℕ → Size d) : Prop := ∀ j, Tendsto (fun n => (R n).L j) atTop atTop

theorem cubical (d : ℕ) : ∃ R : ℕ → Size d, thermo R := by
  refine ⟨fun n => ⟨fun _ => n+3,fun _ => by omega⟩,fun j => ?_⟩
  exact tendsto_atTop_mono (fun n => Nat.le_add_right n 3) tendsto_id

theorem all_thermodynamic (hd : dimensions d) (ht : 0 < T) (R : ℕ → Size d) (h : Fin d → ℝ) :
    (∃ C' p, cluster (fun n => C (R n) T h) C' p) ∧
    ∀ C' p, cluster (fun n => C (R n) T h) C' p →
      (∀ s, 0 < s → Tendsto (fun n => response (R (p n)) T h s) atTop (𝓝 (lap s C'))) ∧
      DC h (fun s => lap s C') := by
  let b := fun n => geometry (R n)
  let ν := fun n => angles (R n)
  exact ⟨volume_exists b ν hd ht h,fun _ _ hc =>
    ⟨fun _ => volume_transform b ν hd ht h hc,volume_dc b ν hd ht h hc⟩⟩

theorem upper_lower {f : ℕ → ℝ} {x r : ℝ} (h : ∀ n, |f n - x| ≤ r) :
    |liminf f atTop - x| ≤ r ∧ |limsup f atTop - x| ≤ r := by
  have a : ∀ᶠ n in atTop, f n ≤ x+r :=
    Eventually.of_forall fun n => by linarith [(abs_le.mp (h n)).2]
  have b : ∀ᶠ n in atTop, x-r ≤ f n :=
    Eventually.of_forall fun n => by linarith [(abs_le.mp (h n)).1]
  have u := isBoundedUnder_of_eventually_le a
  have l := isBoundedUnder_of_eventually_ge b
  have p := limsup_le_of_le l.isCoboundedUnder_le a
  have q := le_liminf_of_le u.isCoboundedUnder_ge b
  have z := liminf_le_limsup u l
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem finite_response_rate (hd : dimensions d) (ht : 0 < T) (R : Size d)
    (h : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (hk : s ≤ 1) :
    |response R T h s - normSq h / 2| ≤ 35 * Real.sqrt s * normSq h / 2 := by
  rw [response,← (av_lap (angles R) hd ht h hs).2]
  exact av_rate (angles R) hd ht h hs hk

theorem envelopes (hd : dimensions d) (ht : 0 < T) (R : ℕ → Size d) (h : Fin d → ℝ) :
    DC h (fun s => liminf (fun n => response (R n) T h s) atTop) ∧
    DC h (fun s => limsup (fun n => response (R n) T h s) atTop) := by
  have e (s : ℝ) (hs : 0 < s) (hk : s ≤ 1) :=
    upper_lower (f := fun n => response (R n) T h s)
      (fun n => finite_response_rate hd ht (R n) h hs hk)
  exact ⟨dc_of_rate h fun s a b => (e s a b).1,dc_of_rate h fun s a b => (e s a b).2⟩

end PureHeat.Lattice
