module

public import Heat.Contraction
public import Heat.Actual

/-! Energy on a clock section depends only on individual incident edges, including at a collision. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Bulk

open Clock Gate Circuit Classical Band
variable {X E : Type*} {w : Wiring X E} {a : E → ℝ} {e : E} {s : Config X E}

def instant (a : ℝ) (q : Gate.State) :=
  ∑ m ∈ Finset.Ioc ⌊0-eps-a⌋ ⌊0+eps-a⌋, dG (0-(a+m)) *
    Circuit.delta (if a + (m:ℝ) ≤ 0 then backward q else q)

theorem instant_eq (hs : Spaced w a) (e : E) (s : Config X E) :
    partialFlow w a e 0 s = instant (a e) (w.get s e) := by
  unfold partialFlow train instant
  apply sum_congr rfl
  intro m hm
  have k := (mem_returns m).mp hm
  congr 2
  split
  next p =>
    have h : (0:ℝ) ≤ 0-eps+step := by norm_num [eps,step]
    have t : (0:ℝ)-eps ≤ 0 := by linarith [eps_pos]
    have he : e ∈ active a (0-eps) 0 := ⟨m,k.1,p⟩
    rw [← hs.input_via 0 (0-eps),hs.read k.1 (p.trans h),Charges.past hs t h,
      (hs.active_matching h).get_update _ _ he]
  next p =>
    exact hs.read (not_le.mp p) (k.2.trans (by norm_num [eps,step])) _

end PureHeat.Bulk
