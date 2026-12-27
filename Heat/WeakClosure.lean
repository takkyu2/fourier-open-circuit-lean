module

public import Heat.WeakEqual

/-! Passage to limits of pairings without assuming a common rate in volume. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

theorem gap_inner (x : Square T F) (y : Square T G) (z : Square T H) :
    (innerV T F G - innerV T F H)^2 ≤ sqV T F * sqV T (fun p => G p-H p) := by
  simpa only [innerV,cov_sub_right x.lp y.lp z.lp,sub_div] using schwarz x (y.minus z)

/-- An error bound uniform in all sufficiently large boxes passes to the limiting pairing. -/
theorem Invariant.closure (h : Invariant T X)
    (a : ∀ δ > 0, ∃ U : Family d, Same T X U Z ∧
      ∀ᶠ l in volumes d, Square T (Y l) ∧ Square T (U l) ∧
        sqV T (fun x => U l x-Y l x) ≤ δ) :
    Same T X Y Z := by
  obtain ⟨B,b,w⟩ := h.bound
  apply Metric.tendsto_nhds.mpr
  intro ε e
  let δ := (ε/2)^2/B
  obtain ⟨U,p,u⟩ := a δ (by unfold δ;positivity)
  filter_upwards [h.square,w,u,Metric.tendsto_nhds.mp p (ε/2) (by positivity)] with l f k q r
  have m := (gap_inner f q.2.1 q.1).trans (mul_le_mul k q.2.2 (sqV_pos _ _) b.le)
  rw [show B*δ = (ε/2)^2 from mul_div_cancel₀ _ b.ne'] at m
  have v := sq_le_sq.mp m
  rw [abs_of_pos (half_pos e),abs_le] at v
  rw [Real.dist_eq,sub_zero,abs_lt] at r ⊢
  constructor <;> linarith

theorem Invariant.null (h : Invariant T X)
    (a : ∀ δ > 0, ∃ U : Family d, Same T X U Y ∧
      ∀ᶠ l in volumes d, Square T (U l) ∧ sqV T (U l) ≤ δ) :
    Invisible T X Y := by
  apply Same.out _ (invisible_zero T X)
  apply Same.symm
  apply h.closure
  intro δ p
  obtain ⟨U,k,w⟩ := a δ p
  refine ⟨U,k,w.mono fun l u => ⟨⟨measurable_const,MemLp.zero⟩,u.1,?_⟩⟩
  simpa using u.2

end PureHeat.Charges
