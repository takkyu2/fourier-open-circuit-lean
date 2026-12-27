module

public import Heat.RateStep
public import Heat.DiagonalSlope

/-! One step down from a vanishing larger diagonal, by a telescoping difference quotient. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

variable {J L : Finset (Port X)} {r : Coeff X}

variable [Countable X] [Countable E]

theorem Complete.slope_part (m : Complete T F)
    (p : 0 < s) (u : j ∉ J) (v : read T F (common (insert j J) s) = 0) (d : L ⊆ J) :
    HasDerivAt (fun t => t^L.card * read T F (mix J L s t)) 0 s := by
  induction L using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero,one_mul,mix_left]
    exact hasDerivAt_const _ _
  | @insert i L b ih =>
    have a := d (mem_insert_self ..)
    have h : L ⊆ J := fun _ k => d (mem_insert_of_mem k)
    have q : ∀ᶠ t in 𝓝 s, 0 ≤ t := (lt_mem_nhds p).mono fun _ g => le_of_lt g
    have r := (ih h).const_mul s
    rw [mul_zero] at r
    have k := m.toWeight.read_limit
      (q.mono fun _ z => mix_ray (insert j J) (insert i L) p.le z)
      (mix_cont (insert j J) (insert i L) s)
    rw [v] at k
    have l := ((show Tendsto (fun t : ℝ => t) (𝓝 s) (𝓝 s) from tendsto_id).pow L.card).mul k
    rw [mul_zero] at l
    exact zero_slope r l (q.mono fun t g => m.increment_scaled a b u h p.le g)

theorem Complete.descend (m : Complete T F) (g : J.Nonempty) (u : j ∉ J)
    (v : ∀ s, 0 < s → read T F (common (insert j J) s) = 0) (s : ℝ) (p : 0 < s) :
    read T F (common J s) = 0 := by
  have a (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun t => t^J.card * read T F (common J t)) 0 r := by
    simpa only [mix_right] using m.slope_part hr u (v _ hr) (Subset.refl J)
  have l : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have q := (l.pow J.card).mul (m.toWeight.diag_limit J
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ t from eventually_mem_nhdsWithin.mono fun _ h => le_of_lt h) l)
  simp only [zero_pow (card_pos.mpr g).ne',zero_mul] at q
  exact (mul_eq_zero.mp (zero_constant a q s p)).resolve_left (pow_ne_zero _ p.ne')

end PureHeat.Ergodic
