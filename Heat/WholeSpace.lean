module

public import Heat.ShiftedGaussian

/-! Differentiation under convolution for bounded continuous data. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


variable {d : ℕ} {τ : ℝ} {G F : ℝ → Space d → ℝ}

def blur (G : ℝ → Space d → ℝ) (T : Temperature d) (τ : ℝ) (x : Space d) :=
  ∫ y, G τ (y-x)*T y

theorem band (ht : 0 < τ) : Set.Icc (τ/2) (τ+1) ∈ 𝓝 τ :=
  Icc_mem_nhds (by linarith) (by linarith)

theorem Moderate.int (h : Moderate G) (T : Temperature d) (ht : 0 < τ)
    (hG : Continuous (G τ)) (x : Space d) : Integrable (fun y => G τ (y-x)*T y) := by
  obtain ⟨f,hf,b⟩ := h.dominates T ht ‖x‖
  exact hf.mono' (by fun_prop) (ae_of_all _ (b τ (mem_of_mem_nhds (band ht)) x le_rfl))

theorem Moderate.cont (h : Moderate G) (T : Temperature d) (ht : 0 < τ)
    (hG : Continuous (G τ)) : Continuous (blur G T τ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨f,hf,b⟩ := h.dominates T ht (‖x‖+1)
  unfold blur
  refine continuousAt_of_dominated (bound:=f)
    (Eventually.of_forall fun _ => by fun_prop) ?_ hf (ae_of_all _ fun _ => by fun_prop)
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖x‖ < ‖x‖+1 by linarith))] with z hz
  exact ae_of_all _ (b τ (mem_of_mem_nhds (band ht)) z (le_of_lt hz))

theorem blur_deriv (h : Moderate G) (hp : Moderate F) (T : Temperature d) (ht : 0 < τ)
    (hG : Continuous (G τ)) (hF : Continuous (F τ)) (x : Space d) (j : Fin d)
    (p : ∀ s y, HasDerivAt (fun u => G τ (y-bumpAt j x u)) (F τ (y-bumpAt j x s)) s) (s : ℝ) :
    HasDerivAt (fun u => blur G T τ (bumpAt j x u)) (blur F T τ (bumpAt j x s)) s := by
  obtain ⟨f,hf,b⟩ := hp.dominates T ht (‖bumpAt j x s‖+1)
  have w : {u | ‖bumpAt j x u‖ ≤ ‖bumpAt j x s‖+1} ∈ 𝓝 s :=
    (bump_cont j x).norm.continuousAt.eventually (ge_mem_nhds (by linarith))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r y => G τ (y-bumpAt j x r)*T y)
    (F':=fun r y => F τ (y-bumpAt j x r)*T y) (bound:=f) w
    (Eventually.of_forall fun _ => by fun_prop) (h.int T ht hG _) (by fun_prop)
    ?_ hf (ae_of_all _ fun y u _ => (p u y).mul_const _)).2
  exact ae_of_all _ fun y u hu => b τ (mem_of_mem_nhds (band ht)) _ hu y


theorem theta_deriv (T : Temperature d) (ht : 0 < τ) (x : Space d) :
    HasDerivAt (theta T x) (blur kt T τ x) τ := by
  obtain ⟨f,hf,b⟩ := (kt_mod d).dominates T ht ‖x‖
  have w := band ht
  have a : HasDerivAt (fun t => blur kernel T t x) (blur kt T τ x) τ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=fun r y => kernel r (y-x)*T y) (F':=fun r y => kt r (y-x)*T y) (bound:=f) w
      (Eventually.of_forall fun _ => by fun_prop) ((kernel_mod d).int T ht (kernel_cont _) _)
      (by fun_prop) (ae_of_all _ fun y u hu => b _ hu _ le_rfl y) hf ?_).2
    exact ae_of_all _ fun y u hu => (kernel_t (by linarith [hu.1] : 0 < u) _).mul_const _
  exact a.congr_of_eventuallyEq (eventually_of_mem w fun _ hr =>
    convolution T.continuous x (by linarith [hr.1]))

end PureHeat.Lattice
