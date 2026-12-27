module

public import Heat.Power

/-! A complete period of a pulse train integrates to a single cell. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open Clock Circuit Band Process
variable {E : Type*} {f : ℝ → ℝ} {r u v : ℝ}

theorem tone_wide (hf : Supported f) (a : E → ℝ)
    (e : E) (h : r ≤ u) (k : u ≤ v) :
    tone a f u e =
    ∑ m ∈ returns a e (r-eps) (v+eps), f (u - (a e + m)) := by
  unfold tone
  refine sum_subset ?_ ?_
  · intro m hm
    rw [mem_returns,Set.mem_Ioc] at hm ⊢
    constructor <;> linarith
  · intro m _ hm
    rw [mem_returns,Set.mem_Ioc] at hm
    apply hf
    by_cases q : u - eps < a e + m
    · exact .inl (by linarith [lt_of_not_ge (fun b => hm ⟨q,b⟩)])
    · exact .inr (by linarith)

theorem tone_cont (hf : Supported f) (hc : Continuous f) (a : E → ℝ) (e : E) :
    Continuous (fun v => tone a f v e) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have h : Continuous (fun u => ∑ m ∈ returns a e (v-1-eps) (v+1+eps),
      f (u - (a e + m))) := by fun_prop
  refine h.continuousAt.congr ?_
  filter_upwards [Icc_mem_nhds (show v-1 < v by linarith) (show v < v+1 by linarith)] with u hu
  exact (tone_wide hf a e hu.1 hu.2).symm

theorem tone_cell (hf : Supported f) (a : E → ℝ) (e : E)
    (h : u ∈ Set.Icc (a e-1/2) (a e+1/2)) :
    tone a f u e = f (u-a e) := by
  have s : returns a e (a e-1/2-eps) (a e+1/2+eps) = {0} := by
    ext m
    rw [mem_returns,Set.mem_Ioc,mem_singleton]
    unfold eps
    constructor
    · rintro ⟨x,y⟩
      have i : (-1:ℤ) < m := by exact_mod_cast (by linarith : (-1:ℝ) < m)
      have j : m < (1:ℤ) := by exact_mod_cast (by linarith : (m:ℝ) < 1)
      omega
    · rintro rfl
      push_cast;constructor <;> linarith
  rw [tone_wide hf a e h.1 h.2,s,sum_singleton,Int.cast_zero,add_zero]

def cellMeasure := volume.restrict (Set.Ioc (-(1/2):ℝ) (1/2))

theorem tone_integral (hf : Supported f) (a : E → ℝ) (e : E) :
    (∫ r, tone a f r e ∂angle) = ∫ r, f r ∂cellMeasure := by
  have p : Function.Periodic (fun r => tone a f r e) 1 := tone_period a f e
  rw [angle,cellMeasure,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  have q := p.intervalIntegral_add_eq 0 (a e-1/2)
  rw [zero_add,show a e-1/2+1 = a e+1/2 by ring] at q
  rw [q,intervalIntegral.integral_congr (g:=fun r => f (r-a e)) (by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun r hr => tone_cell hf a e hr),intervalIntegral.integral_comp_sub_right]
  ring_nf

end PureHeat.Reply
