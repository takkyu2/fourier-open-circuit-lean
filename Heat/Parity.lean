module

public import Heat.Positive

/-! Exact action of the correction on the two nonconstant modes. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Row

def offset (j l : ℕ) : ℝ := (l % 2 : ℕ) - ((j % 2 : ℕ) : ℝ)
def coarse (j l : ℕ) : ℕ := j / 2 + l / 2 + 1
def defect (j l : ℕ) : ℝ :=
  3 * offset j l ^ 2 + 4 * ((coarse j l : ℝ)^2 - 1) - (((j + l + 1 : ℕ) : ℝ)^2 - 1)

theorem twice_coarse (j l : ℕ) : 2 * (coarse j l : ℝ) =
    ((j + l + 1 : ℕ) : ℝ) + 1 - (j % 2 : ℕ) - (l % 2 : ℕ) := by
  simp only [eq_sub_iff_add_eq]
  exact_mod_cast (show 2 * coarse j l + l % 2 + j % 2 = j + l + 1 + 1 by unfold coarse; omega)

theorem first (r j l : ℕ) (hN : 4096 ≤ j + l + 1) :
    ∑ k ∈ range (j+l+1), length r (j+l+1) j k * D (j+l+1) k =
      (1 - 2 * w r) * offset j l := by
  rw [on_centered _ _ _ _ (sumD _) (sumZD _ (by omega)), sumVD]
  by_cases he : (j + l + 1) % 2 = 0
  · simp only [he, ite_true, v, alt_eq, bias, size, offset]
    rcases (show j % 2 = 0 ∧ l % 2 = 1 ∨ j % 2 = 1 ∧ l % 2 = 0 by omega) with
      ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb] <;> field_simp <;> ring
  · have e : l % 2 = j % 2 := by omega
    simp [he, offset, e]

theorem second (r j l : ℕ) (hN : 4096 ≤ j+l+1) :
    ∑ k ∈ range (j+l+1), length r (j+l+1) j k * Q (j+l+1) k =
      -(1 - 2 * w r) * defect j l := by
  rw [on_centered _ _ _ _ (sumQ _) (sumZQ _ (by omega)), sumVQ]
  have hs : size (j+l+1) ≠ 0 :=
    ne_of_gt ((by positivity : (0:ℝ) < ((j+l+1 : ℕ):ℝ) / 2).trans_le (bound_size hN))
  have hm := twice_coarse j l
  have hm' : (coarse j l : ℝ) = (((j+l+1 : ℕ):ℝ) + 1 - (j%2:ℕ) - (l%2:ℕ))/2 := by linarith
  rw [div_eq_iff hs]
  simp only [v, alt_eq, bias, size, defect, hm', offset]
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with ha|ha <;>
    rcases (show l % 2 = 0 ∨ l % 2 = 1 by omega) with hb|hb <;>
    (have hc : (j + l + 1) % 2 = (j % 2 + l % 2 + 1) % 2 := by omega
     simp only [hc, ha, hb]
     norm_num; field_simp; ring_nf)
  all_goals simp

end PureHeat.Row
