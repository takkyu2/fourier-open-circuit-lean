module

public import Heat.Slope

/-! Periodic geometry in the common angular variable and two-time second moments. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

open Clock Circuit Band

variable {X E : Type*} {w : Wiring X E} {a : E → ℝ}

theorem active_period (a : E → ℝ) (t u : ℝ) :
    active a (t+1) (u+1) = active a t u := by
  ext e
  constructor
  · rintro ⟨m,h,k⟩
    exact ⟨m-1,by push_cast; linarith,by push_cast; linarith⟩
  · rintro ⟨m,h,k⟩
    exact ⟨m+1,by push_cast; linarith,by push_cast; linarith⟩

theorem route_period (hs : Spaced w a) (t u : ℝ) : route w a (t+1) (u+1) = route w a t u := by
  have e {t u : ℝ} (h : t ≤ u) : route w a (t+1) (u+1) = route w a t u := by
    refine byIntervals (fun t u => route w a (t+1) (u+1) = route w a t u) ?_ ?_ h
    · intro t u h k
      rw [hs.run (t := t+1) (u := u+1) (by linarith) (by linarith),hs.run h k,active_period]
    · intro t u v _ _ h k
      ext1 s
      rw [← hs.via (t+1) (u+1) (v+1) s,h,k,hs.via]
  rcases le_total t u with h|h
  · exact e h
  · ext1 s
    have q := hs.via (t+1) (u+1) (t+1) s
    rw [e h,hs.route_self] at q
    have e' := congrArg (route w a t u) q
    rw [hs.via,hs.route_self] at e'
    exact e'

theorem tone_period (a : E → ℝ) (F : ℝ → ℝ) (e : E) (t : ℝ) :
    tone a F (t+1) e = tone a F t e := by
  unfold tone
  refine sum_bij' (fun m _ => m-1) (fun m _ => m+1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_returns,Set.mem_Ioc] at hm ⊢
    push_cast; constructor <;> linarith
  · intro m hm
    rw [mem_returns,Set.mem_Ioc] at hm ⊢
    push_cast; constructor <;> linarith
  · intros; omega
  · intros; omega
  · intros; congr 1; push_cast; ring

theorem series_period [Fintype E] (hs : Spaced w a) (x : E → ℝ) (F : ℝ → ℝ) (t : ℝ) :
    series w a x F (t+1) = series w a x F t := by
  ext1 s
  simp only [series,sample hs,tone_period,show t+1-eps = t-eps+1 by ring,route_period hs]

namespace Lattice
variable [Fintype X] {d : ℕ} {b : Moves X d} {a : X → ℝ} {T : ℝ}

theorem path_joint (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ) :
    Measurable (Function.uncurry (path b a h)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · exact fun s => flux_cont (ha.spacing hd) _ _ s
  · intro t
    exact (series_meas (ha.spacing hd) _ _ _).comp ((ha.spacing hd).meas _ _)

theorem path_L2 (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ) (t : ℝ) :
    MemLp (path b a h t) 2 (eqLaw X (Links X d) T) :=
  (J_stats hd ha ht h t).2.1.comp_measurePreserving ((ha.spacing hd).mp ht 0 t)

theorem path_ms (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) (t : ℝ) :
    ms (eqLaw X (Links X d) T) (path b a h t) ≤ B^2 * scale X T h := by
  unfold path
  rw [ms_push ((ha.spacing hd).mp ht _ _) (J_stats hd ha ht h t).1]
  exact J_bound hd ha ht h hb _

theorem path_unit (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ) (t : ℝ)
    (s : PhaseSpace X d) :
    path b a h (t+1) s = path b a h t (route (wiring b) (phase d a) 0 1 s) := by
  have hs := ha.spacing hd
  have eq : J b a h (t+1) = J b a h t := series_period hs _ _ _
  have e := route_period hs 0 t
  rw [zero_add] at e
  rw [path,path,eq,← hs.via 0 1 (t+1),e]

theorem path_cov (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ)
    (t u : ℝ) :
    cov (eqLaw X (Links X d) T) (path b a h (t+1)) (path b a h (u+1)) =
    cov (eqLaw X (Links X d) T) (path b a h t) (path b a h u) := by
  have m (t : ℝ) : Measurable (path b a h t) :=
    (path_joint hd ha h).comp (f := fun z => (t,z)) (measurable_const.prodMk measurable_id)
  rw [funext (path_unit hd ha h t),funext (path_unit hd ha h u),
    cov_push ((ha.spacing hd).mp ht _ _) (m t) (m u)]

theorem path_integral (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ) (t u : ℝ)
    (s : PhaseSpace X d) : (∫ r in 0..u, path b a h (t+r) s) =
    Q b a h t (t+u) (route (wiring b) (phase d a) 0 t s) := by
  rw [intervalIntegral.integral_comp_add_left (fun r => path b a h r s) t,add_zero]
  simp only [path,Q,measured,J,(ha.spacing hd).via]

end Lattice

end PureHeat
