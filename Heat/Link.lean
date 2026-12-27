module

public import Heat.Reweight

/-! Pair tests with prescribed conditional means on opposite sides of a collision. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Grid Classical
variable {p : Pair} {z : State} {c : Code} {r k : ℕ} {ψ : Code → ℝ} {v : ℝ}

variable {f g : Pair → ℝ} {L : State → ℝ} {B C M : ℝ}

structure Probe (B : ℝ) (f : Pair → ℝ) : Prop where
  nonneg : 0 ≤ B
  meas : Measurable f
  small : ∀ p, fuel p → |f p| ≤ B

theorem Probe.zero : Probe 0 (fun _ => 0) :=
  ⟨le_rfl,measurable_const,fun _ _ => (abs_zero).le⟩

theorem Link.meas_left (h : Link f g M L) :
    ∃ f₀, Measurable f₀ ∧ ∀ p, fuel p → f₀ p = f p := by
  obtain ⟨w,hw⟩ := ae_seed.exists
  refine ⟨fun p => ∫ u, L (p,u,w) ∂coin,?_,fun p hp => (h.sides p hp w hw).1⟩
  have m : Measurable (fun z : Pair × ℝ => L (z.1,z.2,w)) :=
    h.meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact (m.stronglyMeasurable.integral_prod_right' (ν:=coin)).measurable

theorem back_avg (hψ : ψ ∘ Code.rev = ψ)
    (ha : ∀ p, fuel p → ∀ v ∈ unit, (∫ u, score r ψ (p,u,v) ∂coin) = 1)
    (hp : fuel p) (hv : ready v) (F : Pair → ℝ) :
    (∫ u, score r ψ (backward (p,v,u))*F (scatter (backward (p,v,u))).1 ∂coin) = F p := by
  have m : (fun u => score r ψ (backward (p,v,u))*F (scatter (backward (p,v,u))).1) =ᵐ[coin]
      fun u => score r ψ (p,u,v)*F p := by
    filter_upwards [ae_seed] with u hu
    have k : clean (p,v,u) := ⟨hp,hv.1,hu.1,hv.2,hu.2⟩
    rw [score_reversed r k,hψ,redo]
    rfl
  rw [integral_congr_ae m,integral_mul_const,ha p hp v hv.1,one_mul]

theorem identity_link (h : Probe B f) :
    Link f f (1*cost 0 * B) (fun z => score 0 pick z * f (scatter z).1) := by
  refine ⟨(score_meas _ _).mul (h.meas.comp (measurable_fst.comp measurable_scatter)),?_,?_⟩
  · intro z hz
    rw [abs_mul]
    exact mul_le_mul (score_bound zero_le_one (fun c _ _ _ => pick_bound c) _)
      (h.small _ hz.scatter_clean.1) (abs_nonneg _) (by
        have := Row.positive_w 0
        unfold cost maxCount;positivity)
  · intro p hp v hv
    refine ⟨pick_avg hp hv.1 _ _,back_avg pick_symmetric ?_ hp hv _⟩
    intro q hq w hw
    simpa only [mul_one] using pick_avg hq hw 0 (fun _ => 1)


theorem mirror_link (h : Probe B f) (r : ℕ) :
    Link (fun p => f (reflect r p)) f (1*cost r * B)
      (fun z => score r mirror z * f (scatter z).1) := by
  refine ⟨(score_meas _ _).mul (h.meas.comp (measurable_fst.comp measurable_scatter)),?_,?_⟩
  · intro z hz
    rw [abs_mul]
    exact mul_le_mul (score_bound zero_le_one (fun c _ _ _ => mirror_bound c) _)
      (h.small _ hz.scatter_clean.1) (abs_nonneg _) (by
        have := Row.positive_w r
        unfold cost maxCount;positivity)
  · intro p hp v hv
    refine ⟨mirror_avg hp hv.1 _ _,back_avg mirror_symmetric ?_ hp hv _⟩
    intro q hq w hw
    simpa only [mul_one] using mirror_avg hq hw r (fun _ => 1)

theorem reflect_clean (hp : fuel p) (r : ℕ) : fuel (reflect r p) :=
  Code.fuel_out (hp.address_patch _ _ (by unfold lastBin count;omega)) hp

/-- Only the means need uniform bounds as the resolution grows. -/
def Access (f g : Pair → ℝ) :=
  ∃ (a : ℕ → Pair → ℝ) (B : ℝ), (∀ n, ∀ p, fuel p → |a n p| ≤ B) ∧
    (∀ n, ∃ M L, Link (a n) g M L) ∧
    ∀ p, fuel p → Tendsto (fun n => a n p) atTop (𝓝 (f p))

theorem Probe.exchange (h : Probe B f) (hc : Continuous f) :
    Access (fun p => f p.swap) f :=
  ⟨fun n p => f (reflect n p),B,fun n _ hp => h.small _ (reflect_clean hp n),
    fun n => ⟨_,_,mirror_link h n⟩,fun _ hp => hc.continuousAt.tendsto.comp (reflect_limit hp)⟩

end PureHeat.Charges
