module

public import Heat.Carry

/-! Cancellation conditioned on the outgoing pair. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Grid Classical
variable {p : Pair} {z : State} {c : Code} {r k : ℕ} {ψ : Code → ℝ} {v : ℝ}

variable {f g : Pair → ℝ} {L : State → ℝ} {B C M : ℝ}

open Real
variable {s t x y h : ℝ}

theorem index_j (q : patch c p) (e : c.r = r) : c.j = firstBin p r := by
  rw [firstBin,← e,q.mesh_eq,q.cells.2.2.1]

theorem bin_width (p : Pair) (r : ℕ) : width p r = firstBin p r + lastBin p r + 1 := rfl

theorem bin_j (p : Pair) (r : ℕ) : firstBin p r < width p r := by rw [bin_width];omega

theorem retain_column (hp : fuel p) (hv : v ∈ unit) (r : ℕ) (s t : ℝ) :
    (∫ u, score r (retain s t ∘ Code.rev) (p,u,v) ∂coin) =
      carry s t (address p r (firstBin p r)) := by
  rw [score_avg hp hv (k:=firstBin p r) ?_,ite_eq_left (bin_j p r)]
  · exact ite_eq_left rfl
  · intro c q e ne
    unfold Function.comp retain
    exact ite_eq_right (show c.j ≠ c.k by rw [index_j q e];exact ne.symm)

theorem relay_column (hp : fuel p) (hv : v ∈ unit) (r : ℕ) (s t : ℝ) :
    (∫ u, score r (relay s t ∘ Code.rev) (p,u,v) ∂coin) =
      carry s t (address p r (firstBin p r)) := by
  have a := bin_j p r
  rw [score_avg hp hv (k:=firstBin p r-1) ?_,ite_eq_left (by omega)]
  · unfold Function.comp relay
    split
    next => rfl
    next h =>
      change ¬ firstBin p r = firstBin p r-1+1 at h
      have z : firstBin p r = 0 := by omega
      simp [carry,z,address]
  · intro c q e ne
    have i := index_j q e
    unfold Function.comp relay
    exact ite_eq_right (show c.j ≠ c.k+1 by omega)

theorem score_flip_integral (hp : fuel p) (hv : ready v) (r : ℕ) (ψ : Code → ℝ) :
    (∫ u, score r ψ (backward (p,v,u)) ∂coin) =
      ∫ u, score r (ψ ∘ Code.rev) (p,u,v) ∂coin := by
  apply integral_congr_ae
  filter_upwards [ae_seed] with u hu
  exact score_reversed r (show clean (p,v,u) from ⟨hp,hv.1,hu.1,hv.2,hu.2⟩) ψ


theorem differential_back (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : fuel p) (hv : ready v) (r : ℕ) :
    (∫ u, differential r s t (backward (p,v,u)) ∂coin) = 0 := by
  have a : 0 ≤ s * maxCount r := by unfold maxCount;positivity
  have i (ψ : Code → ℝ) (h : ∀ c p, patch c p → c.r = r → |ψ c| ≤ s*maxCount r) :
      Integrable (fun u => score r ψ (backward (p,v,u))) coin := by
    have m : Measurable (fun u => score r ψ (backward (p,v,u))) :=
      (score_meas r _).comp (equiv.measurable_invFun.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    exact (integrable_const _).mono' m.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs];exact score_bound a h _)
  unfold differential
  rw [integral_sub
    (i (relay s t) (fun _ _ q e => by rw [← e];exact (charge hs ht q).1))
    (i (retain s t) (fun _ _ q e => by rw [← e];exact (charge hs ht q).2)),
    score_flip_integral hp hv,score_flip_integral hp hv,relay_column hp hv.1,retain_column hp hv.1,
    sub_self]

end PureHeat.Charges
