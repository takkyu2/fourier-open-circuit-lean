module

public import Heat.ThermoMean

/-! Cauchy comparison with no restriction on the relative rates of growth. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL.Probe


open PureHeat.Lattice
variable {d : ℕ} [NeZero d] (f : Probe d)

theorem common_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in volumes d, ∀ k : Size d, |f.spatial l - f.spatial (multiple k l)| < ε := by
  have p : 0 ≤ f.price := by unfold price;positivity
  let s := ε / (4*(f.price+1))
  have hs : 0 < s := by unfold s;positivity
  have small : 2*f.price*s < ε := by
    unfold s
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  have h : Tendsto (fun l : Size d =>
      2*(overhead l+2*boundary l+f.price*s^2)+s*f.bound*boundary l)
      (volumes d) (𝓝 (2*(f.price*s^2))) := by
    simpa using (((overhead_zero d).add ((boundary_zero d).const_mul 2)).add_const
      (f.price*s^2) |>.const_mul 2).add ((boundary_zero d).const_mul (s*f.bound))
  have k : 2*(f.price*s^2) < s*ε := by linarith [mul_lt_mul_of_pos_right small hs]
  filter_upwards [h.eventually (gt_mem_nhds k)] with l r t
  exact lt_of_mul_lt_mul_left ((f.common t l hs.le).trans_lt r) hs.le

omit [NeZero d] in
theorem compare_limit (f : Size d → ℝ)
    (h : ∀ ε > 0, ∃ P : Size d → Prop, (∀ᶠ l in volumes d, P l) ∧
        ∀ l k, P l → P k → |f l-f k| < ε) :
    ∃ a, Tendsto f (volumes d) (𝓝 a) := by
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨P,hp,p⟩ := h ε he
  refine ⟨f '' {l | P l},mem_map.mpr (mem_of_superset hp
    (Set.subset_preimage_image f _)),?_⟩
  rintro _ ⟨l,hl,rfl⟩ _ ⟨k,hk,rfl⟩
  rw [Real.dist_eq]
  exact p l k hl hk

theorem spatial_limit : ∃ a, Tendsto f.spatial (volumes d) (𝓝 a) := by
  refine compare_limit f.spatial fun ε he => ⟨_,f.common_small (half_pos he),?_⟩
  intro l k hl hk
  have v := hk l
  rw [multiple_comm l k] at v
  exact (abs_sub_le (f.spatial l) (f.spatial (multiple k l)) (f.spatial k)).trans_lt (by
    rw [abs_sub_comm _ (f.spatial k)]
    linarith [hl k])

omit [NeZero d] in
theorem continuous_limit (f : Size d → ℝ)
    (p : ∀ ε > 0, ∃ g : Size d → ℝ, (∃ a, Tendsto g (volumes d) (𝓝 a)) ∧
      ∀ᶠ l in volumes d, |f l - g l| < ε) :
    ∃ a, Tendsto f (volumes d) (𝓝 a) := by
  refine compare_limit f ?_
  intro ε he
  have b : 0 < ε/4 := by positivity
  obtain ⟨g,⟨a,q⟩,r⟩ := p _ b
  refine ⟨_,r.and (Metric.tendsto_nhds.mp q _ b),?_⟩
  rintro l k ⟨u,v⟩ ⟨w,y⟩
  rw [Real.dist_eq] at v y
  rw [abs_lt] at u v w y ⊢
  constructor <;> linarith

end PureHeat.PL.Probe
