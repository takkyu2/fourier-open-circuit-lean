module

public import Heat.Relative

/-! Weak convergence for the full periodic lift in the product topology. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice
variable {d : ℕ}

def environment (l : Size d) (x : Heights (geometry l)) : Relative d :=
  relative (x.1 ∘ reduce l) ((covers l).short x.2)

@[fun_prop] theorem environment_cont (l : Size d) : Continuous (environment l) :=
  Continuous.subtype_mk (continuous_pi fun v =>
    ((continuous_apply (reduce l v)).comp continuous_subtype_val).sub
      ((continuous_apply (reduce l 0)).comp continuous_subtype_val)) _

theorem probe_rep (l : Size d) (F : probes d) (f : Probe d)
    (p : ∀ x (hx : short (axes d) x), F.1 (relative x hx) = f.read (axes d) 0 x)
    (x : Heights (geometry l)) : F.1 (environment l x) = f.read (geometry l) 0 x.1 := by
  rw [environment,p,f.covariant (reduce l) (covers l),show reduce l 0 = 0 by ext; simp [reduce]]

theorem environment_int (l : Size d) (F : C(Relative d, ℝ)) :
    Integrable (fun x => F (environment l x)) (angles l) :=
  Integrable.of_bound (F.continuous.comp (environment_cont l)).aestronglyMeasurable ‖F‖
    (ae_of_all _ fun _ => F.norm_coe_le_norm _)

theorem gradient_limit [NeZero d] (F : Relative d → ℝ) (hF : Continuous F) :
    ∃ a, Tendsto (fun l : Size d => ∫ x, F (environment l x) ∂angles l) (volumes d) (𝓝 a) := by
  apply Probe.continuous_limit
  intro ε he
  obtain ⟨G,p⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _
    (separates d) F hF (ε/2) (half_pos he)
  obtain ⟨f,r⟩ := G.2
  refine ⟨fun l => ∫ x, f.read (geometry l) 0 x.1 ∂angles l, f.point_limit,
    Eventually.of_forall fun l => ?_⟩
  simp_rw [← probe_rep l G f r]
  have a := environment_int l G.1
  have b := environment_int l ⟨F,hF⟩
  change Integrable (fun x => F (environment l x)) (angles l) at b
  rw [abs_sub_comm,← integral_sub a b,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => (p (environment l x)).le)).trans_lt (by simpa using half_lt_self he)

/-- Convenience form requiring no bounds or uniformity off the physical support. -/
theorem cylinder_limit [NeZero d] (F : (Sites d → ℝ) → ℝ) (hF : Continuous F) :
    ∃ a, Tendsto (fun l : Size d => ∫ x, F (centered (x.1 ∘ reduce l)) ∂angles l)
      (volumes d) (𝓝 a) :=
  gradient_limit (fun x : Relative d => F x.1) (hF.comp continuous_subtype_val)

end PureHeat.PL
