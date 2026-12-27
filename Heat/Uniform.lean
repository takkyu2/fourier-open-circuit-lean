module

public import Heat.Temperature

/-! Uniformity in the observation window, the starting age and the entire clock field. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Stats Clock
variable {d : ℕ}

def region (d : ℕ) (D U : ℝ) :=
  Metric.closedBall (0 : Space d) (Real.sqrt (d*D^2)) ×ˢ Set.Icc 0 U

theorem compact_region (d : ℕ) (D U : ℝ) : IsCompact (region d D U) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

variable [NeZero d] {R K H D U ε : ℝ} {T : Temperature d}

omit [NeZero d] in

def represents (T : Temperature d) (R : ℝ) (z : Space d × ℝ) (v : ℝ) :=
  ∃ (a : Sites d → ℝ) (t : ℝ) (i : Sites d) (k : ℤ) (w : Ancestry d),
    short (axes d) a ∧ Walk a t i k w ∧ dist (position R i) z.1 ≤ 2/R ∧
    |age a t i k / R^2 - z.2| ≤ 10/R^2 ∧ v = w.val (fun p => sampled T R p.1)

theorem thermal_uniform (hd : dimensions d) (T : Temperature d) (D U : ℝ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z ∈ region d D U, ∀ v, represents T R z v →
      |v-theta T z.1 z.2| ≤ ε := by
  refine uniform_limit (compact_region d D U) (continuous_theta T) (represents T) ?_ he
  intro R y v z hr hy hz _ hp
  choose a t i k w ha hw hi hk hv using hp
  have g := converge_error ((continuous_snd.tendsto z).comp hy) (tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hr)) (Eventually.of_forall hk)
  have u : Tendsto (fun m => position (R m) (i m)) atTop (𝓝 z.1) := by
    have q := squeeze_zero (fun m => dist_nonneg) hi (tendsto_const_nhds.div_atTop hr)
    rw [tendsto_iff_dist_tendsto_zero]
    have r := q.add (tendsto_iff_dist_tendsto_zero.mp ((continuous_fst.tendsto z).comp hy))
    rw [add_zero] at r
    exact squeeze_zero (fun _ => dist_nonneg) (fun m => dist_triangle _ (y m).1 _) r
  rw [show v = _ from funext hv]
  exact walk_temperature hd ha hw hr g u hz.2.1 T

def reach (D U R : ℝ) := D*R + 3*(U*R^2) + 100

structure Started (T : Temperature d) (H D U R : ℝ) (a : Sites d → ℝ)
    (t : ℝ) (q : ℝ → Coeff (Sites d)) : Prop where
  short : Lattice.short (axes d) a
  motion : Solves (axes d) a t q
  initial : CloseOn (q t) (sampled T R) (reach D U R) (H/R)

def Calibrated (T : Temperature d) (D U R ε : ℝ) :=
  ∀ z ∈ region d D U, ∀ v, represents T R z v → |v-theta T z.1 z.2| ≤ ε

variable {a : Sites d → ℝ} {t u τ : ℝ} {q : ℝ → Coeff (Sites d)}
  {x y : Sites d} {k : ℤ}

theorem time_rescale (hr : 0 < R) {s : ℝ} (h : |s-R^2*τ| ≤ 10) :
    |s/R^2-τ| ≤ 10/R^2 := by
  rw [show s/R^2-τ = (s-R^2*τ)/R^2 by field_simp,abs_div,abs_of_pos (pow_pos hr _)]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem Started.layer (hd : dimensions d) (h : Started T H D U R a t q) (hc : Calibrated T D U R ε)
    (hr : 0 < R) (hk : 0 ≤ K) (hT : SlopeBound T K) (hx : Boxed (D*R) x)
    (hτ : τ ∈ Set.Icc 0 U) (hy : Adj (axes d) x y) (ht : t ≤ stamp d a y k)
    (hs : |age a t y k-R^2*τ| ≤ 10) :
    |localT d a q k y - theta T (position R x) τ| ≤ H/R + 24*(K/R) + ε := by
  obtain ⟨w,hw⟩ := walk_exists hd h.short ht
  have z := hc (position R x,τ) ⟨hx.ball hr,hτ⟩ (w.val (fun z => sampled T R z.1))
    ⟨a,t,y,k,w,h.short,hw,by
      dsimp only; rw [dist_comm]; exact (position_near hr hy).trans (by gcongr;norm_num),
      time_rescale hr hs,rfl⟩
  have v := hw.cone hd h.short h.motion (div_nonneg hk hr.le) (hT.grad hr) (hx.adj hy)
    h.initial (by unfold reach;nlinarith [abs_le.mp hs,mul_le_mul_of_nonneg_right hτ.2 (sq_nonneg R)])
  exact (abs_sub_le _ _ _).trans (add_le_add v z)

theorem Started.output (hd : dimensions d) (h : Started T H D U R a t q) (hc : Calibrated T D U R ε)
    (hr : 0 < R) (hk : 0 ≤ K) (hT : SlopeBound T K) (hx : Boxed (D*R) x)
    (hτ : τ ∈ Set.Icc 0 U) (ht : t ≤ u) (hs : |u-t-R^2*τ| ≤ 4) (p : Bool) :
    |q u (p,x) - theta T (position R x) τ| ≤ H/R + 32*(K/R) + ε := by
  have m := div_nonneg hk hr.le
  by_cases g : u ≤ t+4
  · have f := cone_run h.motion m (hT.grad hr) 32
      (B:=D*R) (δ:=H/R) (fun i hi => h.initial i (hi.mono (by
        norm_num [reach]; nlinarith [mul_nonneg (hτ.1.trans hτ.2) (sq_nonneg R)])))
      ht (by norm_num [step];linarith) (p,x) hx
    norm_num at f
    have z : represents T R (position R x,τ) (T (position R x)) := by
      refine ⟨a,stamp d a x 0,x,0,.leaf (x,0),h.short,.stop ⟨le_rfl,by linarith⟩,?_,?_,rfl⟩
      · rw [dist_self];positivity
      · apply time_rescale hr; unfold age; rw [abs_le];constructor <;> linarith [abs_le.mp hs]
    have v := hc (position R x,τ) ⟨hx.ball hr,hτ⟩ (T (position R x)) z
    exact (abs_sub_le _ (T (position R x)) _).trans (add_le_add f v)
  obtain ⟨k,y,e,l,r,j⟩ := window hd h.short h.motion x p (le_of_not_ge g)
  have f {y : Sites d} (hy : Adj (axes d) x y) :
      |localT d a q k y - theta T (position R x) τ| ≤ H/R+24*(K/R)+ε := by
    have a₁ := within hd h.short hy l r
    exact h.layer hd hc hr hk hT hx hτ hy (by linarith)
      (by unfold age; rw [abs_le];constructor <;> linarith [abs_le.mp hs])
  rw [j,abs_le]
  constructor <;> linarith [abs_le.mp (f (y:=x) (.inl rfl)),abs_le.mp (f e)]

theorem uniform_output (hd : dimensions d) (H D U : ℝ) (hk : 0 ≤ K) (hT : SlopeBound T K)
    (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ {a t q}, Started T H D U R a t q →
      ∀ {τ : ℝ}, τ ∈ Set.Icc 0 U → ∀ {x}, Boxed (D*R) x →
      ∀ {u}, t ≤ u → |u-t-R^2*τ| ≤ 4 → ∀ p,
        |q u (p,x) - theta T (position R x) τ| ≤ ε := by
  have g : Tendsto (fun R : ℝ => H/R+32*(K/R)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=H)).div_atTop (tendsto_id (α:=ℝ))).add
      (((tendsto_const_nhds (x:=K)).div_atTop tendsto_id).const_mul 32)
  filter_upwards [thermal_uniform hd T D U (half_pos he),g.eventually (gt_mem_nhds (half_pos he)),
    eventually_gt_atTop 0] with R hc hg hr a t q h τ hτ x hx u ht hs p
  exact (h.output hd hc hr hk hT hx hτ ht hs p).trans (by linarith)

end PureHeat.Lattice
