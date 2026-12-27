module

public import Heat.CurrentVar

/-! Physical Fourier mean and transport of variance estimates to subsets. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R B D K m U τ ε : ℝ}
  {l : Size d} {x y : Sites d}

variable {T : Temperature d}

variable {I : Type*} [Fintype X] {P : X → ℝ}

theorem group_heat (hd : dimensions d) (ha : short b a) (g : Range P m U) (ht : ReadTime t)
    {S : Finset I} {p : I → X} (hp : Set.InjOn p ↑S) (c : I → ℝ) :
    var (conditional U P b a) (fun z => ∑ i ∈ S, c i * heatAt b a t (p i) z) ≤
      4*Gibbs.budget m U * ∑ i ∈ S, c i ^2 := by
  have v := heat_var hd ha g ht (inject S p c)
  rw [inject_sq hp] at v
  simp only [show ∀ z, ∑ i, inject S p c i * heatAt b a t i z =
    ∑ i ∈ S, c i * heatAt b a t (p i) z from fun z => inject_sum S p c (fun i => heatAt b a t i z)] at v
  exact v

theorem group_flow (hd : dimensions d) (ha : short b a) (g : Range P m U) (ht : ReadTime t)
    {S : Finset I} {p : I → Links X d} (hp : Set.InjOn p ↑S) (c : I → ℝ) :
    var (conditional U P b a) (fun z => ∑ i ∈ S, c i * through b a t (p i) z) ≤
      4*Gibbs.budget m U * (t+13) * ∑ i ∈ S, c i ^2 := by
  have v := through_var hd ha g ht (inject S p c)
  rw [inject_sq hp] at v
  simp only [show ∀ z, ∑ i, inject S p c i * through b a t i z =
    ∑ i ∈ S, c i * through b a t (p i) z from fun z => inject_sum S p c (fun i => through b a t i z)] at v
  exact v

variable [NeZero d]

theorem current_mean (hd : dimensions d) (g : Range T m U)
    {A : ℝ → Temperature d} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ∀ {a}, short (geometry l) a →
      ∀ {x}, Boxed (D*R) x → ∀ j,
        |avg (preparation l R U (A R) a) (through (geometry l) a (R^2*τ) (reduce l x,j,true)) / R +
          Vgrad T τ j (position R x)/2| ≤ ε := by
  have e : Tendsto (fun R : ℝ => 4*cap m U/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventual_read ht,whole_mean hd g qA hT hk ht D (half_pos he),
    e.eventually (gt_mem_nhds (half_pos he)),eventually_gt_atTop 0] with R hR f er hr
  filter_upwards [f] with l fl a ha x hx j
  have r := through_error hd ha (profile_range (qA.bounds R) l R) hR (reduce l x,j,true)
  have u := div_le_div_of_nonneg_right r hr.le
  have p (x : ℝ) : |x|/R = |x/R| := by rw [abs_div,abs_of_pos hr]
  rw [p] at u
  have v := fl ha hx j
  unfold preparation at v ⊢
  rw [sub_div] at u
  rw [abs_le]
  constructor <;> linarith [abs_le.mp v,abs_le.mp u]

end PureHeat.Lattice
