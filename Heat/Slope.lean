module

public import Heat.Corrector
public import Heat.BandStats

/-! Uniform affine bounds on the Einstein–Helfand variance of the continuous current. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

open Clock Circuit Classical

theorem ms_add_young {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {c : ℝ} (hc : 0 < c) :
    |ms μ (fun z => f z + g z) - ms μ f| ≤ c * ms μ f + (1 + 1/c) * ms μ g := by
  have r := ms_pos μ (fun z => c*f z + g z)
  have s := ms_pos μ (fun z => c*f z - g z)
  rw [ms_add (hf.const_mul _) hg,ms_const_mul,cov_mul_left] at r
  rw [ms_sub (hf.const_mul _) hg,ms_const_mul,cov_mul_left] at s
  rw [ms_add hf hg,abs_le]
  constructor <;> field_simp <;> nlinarith [mul_nonneg hc.le (ms_pos μ g)]

namespace Lattice

open Band
variable {X : Type*} [Fintype X] {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u T : ℝ}

def edgeTerm (T : ℝ) (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (t : ℝ)
    (s : PhaseSpace X d) : ℝ :=
  endpoint (wiring b) (phase d a) (drive h) t s - psi T b a h t s

def Q (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (t u : ℝ) : PhaseSpace X d → ℝ :=
  measured (wiring b) (phase d a) (drive h) t u

theorem Q_exact (hd : dimensions d) (ha : short b a) (T : ℝ) (h : Fin d → ℝ)
    (h₁ : t ≤ u) (s : PhaseSpace X d) :
    Q b a h t u s = innovations (wiring b) (phase d a) (signDrive h) t u s +
      (edgeTerm T b a h u (route (wiring b) (phase d a) t u s) - edgeTerm T b a h t s) := by
  unfold Q edgeTerm
  rw [measured_exact (ha.spacing hd) _ h₁,← corrector_identity hd ha T h h₁]
  ring

theorem term_control (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (t : ℝ) :
    Measurable (edgeTerm T b a h t) ∧ MemLp (edgeTerm T b a h t) 2 (eqLaw X (Links X d) T) ∧
    ms (eqLaw X (Links X d) T) (edgeTerm T b a h t) ≤ 4 * scale X T h := by
  have hs := ha.spacing hd
  have hm : Measurable (psi T b a h t) := linear_meas _ _ _
  have p : MemLp (psi T b a h t) 2 (eqLaw X (Links X d) T) := linear_L2 ht _ _
  have r := (series_stats hs ht (drive h) dG t).1
  have u := series_bound hs ht (drive h) dG_bound t
  rw [sum_drive,one_pow,mul_one] at u
  have v := psi_ms hd b a ht h t
  refine ⟨(series_meas hs (drive h) dG t).sub hm,r.sub p,(ms_sub_bound r p).trans ?_⟩
  unfold scale at v ⊢
  linarith

theorem discrepancy (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (t u : ℝ) :
    let D := fun s => edgeTerm T b a h u (route (wiring b) (phase d a) t u s) - edgeTerm T b a h t s
    MemLp D 2 (eqLaw X (Links X d) T) ∧ ms (eqLaw X (Links X d) T) D ≤ 16 * scale X T h := by
  obtain ⟨m,p,v⟩ := term_control hd ha ht h u
  obtain ⟨_,q,y⟩ := term_control hd ha ht h t
  have mp := (ha.spacing hd).mp ht t u
  have r : MemLp (fun z => edgeTerm T b a h u (route (wiring b) (phase d a) t u z)) 2
      (eqLaw X (Links X d) T) := p.comp_measurePreserving mp
  refine ⟨r.sub q,(ms_sub_bound r q).trans ?_⟩
  rw [ms_push mp m]; linarith

theorem Q_L2 (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ) (h₁ : t ≤ u) :
    MemLp (Q b a h t u) 2 (eqLaw X (Links X d) T) := by
  rw [funext (Q_exact hd ha T h h₁)]
  exact (innovations_ms ht (ha.spacing hd) _ h₁).1.add (discrepancy hd ha ht h _ _).1

theorem Q_meas (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ) (h₁ : t ≤ u) :
    Measurable (Q b a h t u) := by
  rw [funext (Q_exact hd ha 1 h h₁)]
  have k := ha.spacing hd
  exact (k.total_meas (F := fun e q => signDrive h e * xi q)
    (fun _ => measurable_const.mul xi_meas) t u).add
    (((term_control hd ha zero_lt_one h u).1.comp (k.meas t (u-t))).sub
      (term_control hd ha zero_lt_one h t).1)

theorem J_stats (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (t : ℝ) :
    Measurable (J b a h t) ∧ MemLp (J b a h t) 2 (eqLaw X (Links X d) T) ∧
    (∫ s, J b a h t s ∂eqLaw X (Links X d) T) = 0 := by
  have e := series_stats (ha.spacing hd) ht (drive h) g t
  exact ⟨series_meas (ha.spacing hd) _ _ _,e.1,e.2.1⟩

theorem J_bound (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) {B : ℝ} (hb : ∀ y, |g y| ≤ B) (t : ℝ) :
    ms (eqLaw X (Links X d) T) (J b a h t) ≤ B^2 * scale X T h := by
  have r := series_bound (ha.spacing hd) ht (drive h) hb t
  rw [sum_drive] at r
  exact r.trans (le_of_eq (by unfold scale; ring))

def error (c : ℝ) := 1 + c + (1 + 1/c)*16

theorem error_pos {c : ℝ} (hc : 0 < c) : 0 < error c := by unfold error; positivity

theorem Q_slope (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (h₁ : t ≤ u) {c : ℝ} (hc : 0 < c) :
    |ms (eqLaw X (Links X d) T) (Q b a h t u) - (u-t) * scale X T h|
    ≤ (c*(u-t) + error c) * scale X T h := by
  have hs := ha.spacing hd
  have r := innovations_ms ht hs (signDrive h) h₁
  have f := noise_slope hd ha ht h h₁
  have d := discrepancy hd ha ht h t u
  have y := ms_add_young r.1 d.1 hc
  rw [funext (Q_exact hd ha T h h₁)]
  have b₁ := mul_le_mul_of_nonneg_left (abs_le.mp f).2 hc.le
  have b₂ := mul_le_mul_of_nonneg_left d.2 (show 0 ≤ 1 + 1/c by positivity)
  unfold error
  rw [abs_le] at f y ⊢
  constructor <;> linarith

theorem Q_linear (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (h₁ : t ≤ u) :
    ms (eqLaw X (Links X d) T) (Q b a h t u) ≤ (2*(u-t) + 34) * scale X T h := by
  have e := (abs_le.mp (Q_slope hd ha ht h h₁ zero_lt_one)).2
  norm_num [error] at e
  linarith

end Lattice

end PureHeat
