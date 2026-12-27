module

public import Heat.Matched

/-! From the true local Gibbs measure to the diffusing physical components. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R B D K m U τ ε : ℝ}
  {l : Size d} {x y : Sites d}

variable {T : Temperature d}

theorem eventual_read (ht : 0 ≤ τ) : ∀ᶠ R : ℝ in atTop, ReadTime (R^2*τ) := by
  rcases ht.eq_or_lt with e|p
  · exact Eventually.of_forall fun R => .inl (by rw [← e,mul_zero])
  · have h : Tendsto (fun R : ℝ => R^2*τ) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_mul_const p
    exact (h.eventually (eventually_ge_atTop (2*eps))).mono fun _ hx => .inr hx

theorem microscopic_shift (ht : ReadTime (R^2*τ)) (h : 0 < τ) (hr : 0 < R) :
    eps ≤ R^2*τ-eps ∧ |R^2*τ-eps-eps-R^2*τ| ≤ 4 := by
  have a : 2*eps ≤ R^2*τ := ht.resolve_left (by positivity)
  constructor
  · linarith
  · rw [abs_le]; unfold eps;constructor <;> linarith

variable [NeZero d]

theorem physical_mean (hd : dimensions d) (g : Range T m U)
    {A : ℝ → Temperature d} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ∀ {a}, short (geometry l) a →
      ∀ {x}, Boxed (D*R) x → ∀ s,
        |avg (preparation l R U (A R) a) (seen (geometry l) a (R^2*τ) (s,reduce l x)) -
          theta T (position R x) τ| ≤ ε := by
  have z : Tendsto (fun R : ℝ => startup K m U / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [qA.window hd D τ,eventual_read ht,uniform_output hd (startup K m U) D τ hk hT he,
    z.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with R same h u zR hr
  filter_upwards [eventually_wide d (reach D τ R+1)] with l hl a ha x hx s
  have r := profile_range (qA.bounds R) l R
  have q := matched_start hd ha g hT hk hr hl (qA.bounds R) same
  have y (v : ℝ) (e : eps ≤ v) (p : |v-eps-R^2*τ| ≤ 4) :
      |mean (preparation l R U (A R) a) (arrive (geometry l) a v) (s,reduce l x) -
        theta T (position R x) τ| ≤ ε := by
    rw [← chart_mean hd ha]
    exact u q ⟨ht,le_rfl⟩ hx e p s
  refine seen_avg hd ha r h _ ?_ (y _ (by nlinarith [mul_nonneg (sq_nonneg R) ht])
    (by rw [add_sub_cancel_right,sub_self,abs_zero];norm_num))
  rcases ht.eq_or_lt with eq|p
  · subst τ
    simp only [mul_zero,zero_sub,theta_zero T.continuous]
    apply le_trans _ zR.le
    exact (matched_means hd ha g hT hk hr (hl.mono (by unfold reach;linarith))
      (qA.bounds R) (fun i hi => same i (hi.mono (by unfold reach;linarith))) hx s).1
  · exact y _ (microscopic_shift h p hr).1 (microscopic_shift h p hr).2

theorem total_mean (hd : dimensions d) (g : Range T m U)
    {A : ℝ → Temperature d} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ∀ {a}, short (geometry l) a →
      ∀ {x}, Boxed (D*R) x →
        |avg (preparation l R U (A R) a) (heatAt (geometry l) a (R^2*τ) (reduce l x)) -
          2 * theta T (position R x) τ| ≤ ε := by
  filter_upwards [physical_mean hd g qA hT hk ht D (half_pos he),eventual_read ht] with R h hR
  filter_upwards [h] with l f a ha x hx
  have r := profile_range (qA.bounds R) l R
  have := conditional_prob hd ha r
  change |avg (conditional U (profile l (A R) R) (geometry l) a)
    (fun z => seen (geometry l) a (R^2*τ) (false,reduce l x) z +
      seen (geometry l) a (R^2*τ) (true,reduce l x) z) - _| ≤ _
  rw [avg_add (seen_L2 hd ha r hR _) (seen_L2 hd ha r hR _),abs_le]
  have h₁ := abs_le.mp (f ha hx false)
  have h₂ := abs_le.mp (f ha hx true)
  unfold preparation at h₁ h₂
  constructor <;> linarith

def whole (b : Moves X d) (a : X → ℝ) (t : ℝ) :=
  trial (wiring b) (phase d a) eps (eps+t) (arrive b a eps)

theorem whole_mean (hd : dimensions d) (g : Range T m U)
    {A : ℝ → Temperature d} (qA : LocalMatch T A m U)
    (hT : SlopeBound T K) (hk : 0 ≤ K) (ht : 0 ≤ τ) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d, ∀ {a}, short (geometry l) a →
      ∀ {x}, Boxed (D*R) x → ∀ j,
        |avg (preparation l R U (A R) a) (whole (geometry l) a (R^2*τ) (reduce l x,j,true)) / R +
          Vgrad T τ j (position R x)/2| ≤ ε := by
  filter_upwards [qA.window hd (D+1) τ,uniform_wire hd hk hT ht (startup_nonneg K m U hk)
    (show 0 ≤ cap m U from Real.sqrt_nonneg _) D he,eventually_gt_atTop 0] with R same u r
  filter_upwards [eventually_wide d (reach (D+1) τ R+1)] with l hl a ha x hx j
  have v := profile_range (qA.bounds R) l R
  have := conditional_prob hd ha v
  have b := starting hd ha v
  have s := matched_start hd ha g hT hk r hl (qA.bounds R) same
  have p := reports hd ha (covers l) b.toStage eps x j
  have w := u s (trace_bound hd ha (reduce l) b eps) hx p
  unfold preparation whole
  rw [trial_mean (ha.spacing hd) b.toStage]
  exact w

end PureHeat.Lattice
