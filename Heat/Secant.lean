module

public import Heat.FourierField

/-! From fixed-length secants to one-step gradients on a diffusive mesh. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock
variable {d : ℕ} {R δ A B C : ℝ} {j : Fin d} {i : Sites d}

theorem shift_compact (h : Boxed (B*R) i) {n : ℕ} (hn : (n:ℝ) ≤ R) :
    Boxed ((B+1)*R) (shift j n i) := by
  intro k
  by_cases e : k=j
  · subst k
    simp only [shift,Pi.add_apply,Pi.single_eq_same,Int.cast_add,Int.cast_natCast]
    exact (abs_add_le _ _).trans (by linarith [h j,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)])
  · simp only [shift,Pi.add_apply,Pi.single_eq_of_ne e,add_zero]
    linarith [h k,Nat.cast_nonneg (α:=ℝ) n]

theorem scaled_shift (R : ℝ) (j : Fin d) (n : ℕ) (i : Sites d) :
    position R (shift j n i) = bumpAt j (position R i) (n/R) := by
  ext k;by_cases e : k=j <;> simp [e,bumpAt,shift,add_div]

theorem mesh_limit {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (hh : 0 ≤ δ) :
    Tendsto (fun n => (blocks (r n) δ:ℝ) / r n) atTop (𝓝 δ) := by
  refine converge_error tendsto_const_nhds ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hr) ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n h
  rw [abs_of_nonpos (sub_nonpos.mpr (cells h hh).1),neg_sub]
  exact (cells h hh).2

theorem limit_by_secants {u : ℕ → ℝ} {f : ℝ → ℝ} {v : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 v)) (C : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 (f (δ^2))) ∧
      ∀ᶠ n in atTop, |s n - u n| ≤ C*δ) : Tendsto u atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have h' : Tendsto (fun δ : ℝ => δ^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ))
        (s:=Set.Ioi 0))).pow 2
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact pow_pos (show 0 < r from hr) 2
  have er : 0 < ε/3 := by positivity
  have c : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ))
      (s:=Set.Ioi 0))).const_mul C
  obtain ⟨δ,hd,hd',hc,hq⟩ := (show ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ δ ≤ 1 ∧ C*δ < ε/3 ∧ dist (f (δ^2)) v < ε/3 from
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds zero_lt_one)).and ((c.eventually (gt_mem_nhds er)).and
      (Metric.tendsto_nhds.mp (hf.comp h') _ er)))).exists
  obtain ⟨s,hs,k⟩ := h δ hd hd'
  filter_upwards [k,Metric.tendsto_nhds.mp hs _ er] with n hn hn'
  rw [Real.dist_eq] at hn' hq ⊢
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp hn,abs_lt.mp hn',abs_lt.mp hq]


theorem diffusive_gradient {f : ℕ → Sites d → ℝ} {r : ℕ → ℝ} {i : ℕ → Sites d}
    {F : Space d → ℝ} {x : Space d} {v : ℝ}
    (j : Fin d) (hf : ∀ n, Defect j (f n) C)
    (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : ∀ n, Bdd (f n) (A*(r n)^2))
    (hr : Tendsto r atTop atTop) (hr₁ : ∀ n, 1 ≤ r n)
    (hi : ∀ n, Boxed (B*r n) (i n))
    (hx : Tendsto (fun n => position (r n) (i n)) atTop (𝓝 x))
    (hF : ∀ {k : ℕ → Sites d} {y : Space d},
      (∀ n, Boxed ((B+1)*r n) (k n)) →
      Tendsto (fun n => position (r n) (k n)) atTop (𝓝 y) →
      Tendsto (fun n => f n (k n) / (r n)^2) atTop (𝓝 (F y)))
    (hd : Tendsto (fun z => (F (bumpAt j x z)-F x)/z) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun n => diff j 1 (f n) (i n) / r n) atTop (𝓝 v) := by
  let L := 2*A+16*C
  have hL : 0 ≤ L := by unfold L; positivity
  have e (n) : Bdd (diff j 1 (f n)) (L*r n) := (hf n).scale hc ha (hb n) (hr₁ n)
  have p (n) : 0 < r n := lt_of_lt_of_le zero_lt_one (hr₁ n)
  have b := hF (fun n => (hi n).mono (by linarith [hr₁ n])) hx
  apply limit_by_secants hd (2*L+32*C)
  intro δ hg hδ
  let m (n : ℕ) := blocks (r n) (δ^2)
  have a (n) : (m n:ℝ) ≤ δ^2*r n := by
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg (p n).le (sq_nonneg _))
  have l : Tendsto (fun n => (m n:ℝ)/r n) atTop (𝓝 (δ^2)) := mesh_limit hr (sq_nonneg _)
  have k (n) : Boxed ((B+1)*r n) (shift j (m n) (i n)) :=
    shift_compact (hi n) ((a n).trans (mul_le_of_le_one_left (p n).le (by nlinarith)))
  have z : Tendsto (fun n => position (r n) (shift j (m n) (i n))) atTop
      (𝓝 (bumpAt j x (δ^2))) := by
    simp only [scaled_shift,bumpAt]
    have c : Continuous (fun s : ℝ => EuclideanSpace.single (𝕜:=ℝ) j s) := by
      have a := bump_cont j 0
      unfold bumpAt at a
      simpa using a
    exact hx.add ((c.tendsto _).comp l)
  refine ⟨fun n => diff j (m n) (f n) (i n) / (m n * r n),?_,?_⟩
  · apply (((hF k z).sub b).div l (by positivity)).congr'
    filter_upwards [l.eventually (lt_mem_nhds (by positivity : 0 < δ^2))] with n hn
    have hp := p n
    have hm : (0:ℝ) < m n := by simpa using (lt_div_iff₀ hp).mp hn
    simp only [Pi.div_apply,diff]
    field_simp
  · filter_upwards [l.eventually (lt_mem_nhds (by positivity : 0 < δ^2)),
      (hr.const_mul_atTop hg).eventually (eventually_ge_atTop 1)] with n hn hz
    have hm : (0:ℝ) < m n := by simpa using (lt_div_iff₀ (p n)).mp hn
    exact (hf n).secant hc hL (e n) (p n) hz (a n) (by exact_mod_cast hm) _

end PureHeat.Lattice
