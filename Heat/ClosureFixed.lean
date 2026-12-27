module

public import Heat.Frozen

/-! Stability passes to the thermodynamic seminorm closure. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical
variable {d : ℕ} {l : Size d} {t u T : ℝ}

variable {F G H : Box l → ℝ} {L B C K δ ε : ℝ} {b : Bool}

variable {X Y Z : Family d}

open Gate
variable {W V : Window l} {E : ColumnAt l} {e f : Wire l}
  {M : ℝ} {n m : ℕ}

variable {f₀ f₁ : Pair → ℝ} {P : State → ℝ}

open Stats Gibbs
variable {x y : Gas l} {i : SitesOf l} {A : ColumnFamily d} {D : Panel d}

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {N : ℕ} {ρ : Fin N → Idx d}

variable {v w : Letter} {f g : ℝ → ℝ}

theorem inL2_zero (T : ℝ) (d : ℕ) : InL2 T (0 : Family d) :=
  Eventually.of_forall fun _ => ⟨measurable_const,MemLp.zero⟩

theorem bounded_zero (T : ℝ) (d : ℕ) : Bounded T (0 : Family d) :=
  Bounded.of_le (B:=0) (inL2_zero T d) (Eventually.of_forall fun l => by simp [sqV,ms])

theorem Bounded.add (p : Bounded T X) (q : Bounded T Y) : Bounded T (X+Y) := by
  obtain ⟨B,_,b⟩ := p.bound
  obtain ⟨C,_,c⟩ := q.bound
  refine Bounded.of_le (p.sq.plus q.sq) (B:=2*(B+C)) ?_
  filter_upwards [b,c,p.sq,q.sq] with l e r f g
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add e r) (by norm_num : (0:ℝ) ≤ 2))
  rw [sqV,sqV,sqV,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ms_add_bound f.lp g.lp) (vol_pos l).le

theorem Bounded.scale (p : Bounded T X) (s : ℝ) : Bounded T (s • X) := by
  obtain ⟨B,_,b⟩ := p.bound
  refine Bounded.of_le (p.sq.mul s) (B:=s^2*B) ?_
  filter_upwards [b] with l e
  exact (sqV_mul T s (X l)).le.trans (mul_le_mul_of_nonneg_left e (sq_nonneg _))

theorem sqV_flip (T : ℝ) (F G : Box l → ℝ) :
    sqV T (fun x => F x-G x) = sqV T (fun x => G x-F x) := by
  have e (x) : (F x-G x)^2 = (G x-F x)^2 := by ring
  simp only [sqV,ms,e]

theorem fixed_of_near {S : Set (Family d)} (hd : dimensions d) (ht : 0 < T)
    (p : InL2 T X) (k : Near T X S) (a : ∀ Y ∈ S, InL2 T Y ∧ Stable Y) : Fixed T X := by
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε h
  obtain ⟨Y,b,w⟩ := k (ε/8) (by positivity)
  obtain ⟨f,g⟩ := a Y b
  filter_upwards [p,w,f] with l e r u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sqV_pos _ _)]
  have m := advance_mp hd ht l t
  have i : sqV T (fun x => shift t Y l x-shift t X l x) ≤ ε/8 :=
    (sqV_pull (u.minus e) m).le.trans ((sqV_flip T (Y l) (X l)).le.trans r)
  rw [g t] at i
  exact (square_triangle e u (e.pull m)).trans_lt
    ((mul_le_mul_of_nonneg_left (add_le_add r i) (by norm_num : (0:ℝ) ≤ 2)).trans_lt (by linarith))

end PureHeat.Charges
