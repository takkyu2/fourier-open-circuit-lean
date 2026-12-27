module

public import Heat.GateMoments

/-! The full canonical form on two angle-momentum pairs and the internal pair. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gate

theorem linear_symplectic {c : Code} (hc : 0 < c.len) (v w : Chart) :
    omega (linear c v) (linear c w) = omega v w := by
  dsimp [omega,linear]
  field_simp

theorem lift_at {c : Code} {a : Chart} (h : a.2 ∈ tile c) :
    ∀ᶠ b in 𝓝 a, lift b = lift a + linear c (b-a) := by
  filter_upwards [(tile_open c).preimage continuous_snd |>.mem_nhds h] with b hb
  change b.2 ∈ tile c at hb
  rw [lift,lift,scatter_tile hb,scatter_tile h]
  ext <;> dsimp [Code.act, Code.hit, Code.tape,linear] <;> ring

theorem lift_smooth {a : Chart} (h : regular a.2) : ContDiffAt ℝ ⊤ lift a := by
  obtain ⟨c,hc⟩ := h
  refine ContDiffAt.congr_of_eventuallyEq ?_ (lift_at (a := a) hc)
  unfold linear
  fun_prop

theorem cast_linear (c : Code) : ∃ L : Chart →L[ℝ] Chart, ∀ v, L v = linear c v := by
  let f : Chart →ₗ[ℝ] Chart :=
    { toFun := linear c
      map_add' := by
        intro v w
        ext <;> simp [linear, add_div, mul_add]
      map_smul' := by
        intro t v
        ext <;> simp [linear] <;> ring }
  exact ⟨f.toContinuousLinearMap,fun _ => rfl⟩

theorem symplectic {a : Chart} (h : regular a.2) (v w : Chart) :
    omega (fderiv ℝ lift a v) (fderiv ℝ lift a w) = omega v w := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨L,hL⟩ := cast_linear c
  have e : lift =ᶠ[𝓝 a] fun b => lift a + L (b-a) := by
    filter_upwards [lift_at (a := a) hc] with b hb
    rw [hL]; exact hb
  have hd : HasFDerivAt lift L a := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ e
    simp only [map_sub]
    exact (L.hasFDerivAt.sub_const _).const_add _
  rw [hd.fderiv,hL,hL]
  exact linear_symplectic (patch.width hc.1).1 v w

end PureHeat.Gate
