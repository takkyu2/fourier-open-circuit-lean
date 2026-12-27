module

public import Heat.NoStretch
public import Heat.FourierTwo

/-! Simultaneous zero stretch flux along any cutting segment in two dimensions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Cut

open Stats Clock Circuit Band Gibbs PureHeat.Lattice Classical
variable {R m U τ σ ε : ℝ} {T : Temperature 2}

theorem zero_side (l : Segment) (g : Range T m U) (ht : 0 ≤ τ) (hu : 0 ≤ σ)
    (j : Fin 2) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ B : Size 2,
    Accuracy (physicalGibbs B U T R) (crossChange l B j R τ σ) 0 ε := by
  filter_upwards [no_stretch (I:=ℕ) two_dim g ht hu (ceiling l j) he,
    eventually_ge_atTop 1] with R h r B
  unfold crossChange
  by_cases hn : l.normal j = 0
  · have := localGibbs_prob two_dim g B R
    simp only [hn,ite_true]
    exact ⟨memLp_const _,by simp [ms,he.le]⟩
  simp only [ite_eq_right hn]
  refine h B (range (number l R j)) (fun _ => (hand (l.normal j):ℝ)*(1/R)*(1/R))
    (fun n => reduce B (edgeStart l R j n)) ?_
  have p : 0 < R := by linarith
  simp only [sum_const,nsmul_eq_mul,abs_mul,hand_abs,one_mul,
    abs_of_pos (by positivity : 0 < 1/R)]
  rw [← mul_assoc,mul_one_div]
  exact div_le_div_of_nonneg_right (count_scaled r hn) p.le

theorem zero_cut (l : Segment) (g : Range T m U) (ht : 0 ≤ τ) (hu : 0 ≤ σ) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ B : Size 2, Accuracy (physicalGibbs B U T R)
      (fun x => ∑ j, crossChange l B j R τ σ x) 0 ε := by
  have e : 0 < ε/4 := by positivity
  filter_upwards [zero_side l g ht hu 0 e,zero_side l g ht hu 1 e] with R h k B
  have := localGibbs_prob two_dim g B R
  have r := ((h B).add (k B)).mono (by linarith : 2*(ε/4+ε/4) ≤ ε)
  simpa only [zero_add,Fin.sum_univ_two] using r

end PureHeat.Cut
