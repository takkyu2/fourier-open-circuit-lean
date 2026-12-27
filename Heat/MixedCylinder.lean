module

public import Heat.CylinderLimit

/-! Replace equal positive parameters one at a time. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

/-- The ports of J are varied one by one. Those already varied form L. -/
def mix (J L : Finset (Port X)) (s t : ℝ) :=
  cyl J (fun i => if i ∈ L then t else s)

theorem mix_left (J : Finset (Port X)) (s t : ℝ) : mix J ∅ s t = common J s := by
  apply cyl_match
  simp

theorem mix_right (J : Finset (Port X)) (s t : ℝ) : mix J J s t = common J t := by
  apply cyl_match
  exact fun i g => ite_eq_left g

theorem mix_ray (J L : Finset (Port X)) (p : 0 ≤ s) (q : 0 ≤ t) : Ray (mix J L s t) :=
  cyl_ray (fun _ _ => by split <;> assumption)

theorem mix_old (a : i ∈ J) (b : i ∉ L) (s t : ℝ) :
    mix J L s t = fun z => mix (J.erase i) L s t z * wave s (z i) := by
  ext z
  unfold mix
  conv_lhs => rw [← insert_erase a,cyl_insert (notMem_erase _ _),ite_eq_right b]

theorem mix_new (a : i ∈ J) (L : Finset (Port X)) (s t : ℝ) :
    mix J (insert i L) s t = fun z => mix (J.erase i) L s t z * wave t (z i) := by
  have k : mix (J.erase i) (insert i L) s t = mix (J.erase i) L s t :=
    cyl_match fun j h => by simp [(mem_erase.mp h).1]
  ext z
  rw [← k]
  unfold mix
  conv_lhs => rw [← insert_erase a,cyl_insert (notMem_erase _ _),ite_eq_left (mem_insert_self ..)]

theorem mix_cont (J L : Finset (Port X)) (s : ℝ) (z : Coeff X) :
    Tendsto (fun t => mix J L s t z) (𝓝 s) (𝓝 (common J s z)) := by
  have p : Continuous (fun t => mix J L s t z) := by
    unfold mix cyl
    refine continuous_finsetProd _ fun i _ => ?_
    by_cases h : i ∈ L <;> simp only [wave,h,↓reduceIte] <;> fun_prop
  simpa only [mix,ite_self,common] using p.tendsto s

end PureHeat.Ergodic
