module

public import Heat.Reserve
public import Heat.WeakClosure

/-! Swap and tangent identities at every matching where the pair is active. -/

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

theorem attach_diff (E : ColumnAt l) (W : Window l) (f g : Pair → ℝ) (x : Box l) :
    attach E W f x - attach E W g x = attach E W (fun p => f p - g p) x := by
  simp only [attach,totalOf,marked,mul_sub,sum_sub_distrib]

theorem Invariant.access (h : Invariant T X)
    (g : Probe B f₀) (j : Probe C f₁) (a : Access f₀ f₁)
    (m : 0 ≤ M) (k : ∀ᶠ l in volumes d, Frame t u (A l) M n (D l))
    (p : ∀ᶠ l in volumes d, Aligned (A l) ∧ Spare (A l) M n (D l)) :
    Same T X (read t (transfer A D f₀)) (read t (transfer A D f₁)) := by
  obtain ⟨w,U,c,e,d,r⟩ := a.approx g h.temp
  apply h.closure
  intro δ v
  have b := r.const_mul (M^2) |>.const_mul ((n+1:ℕ):ℝ)
  rw [mul_zero,mul_zero] at b
  obtain ⟨N,q⟩ := (b.eventually (gt_mem_nhds v)).exists
  obtain ⟨L,P,y⟩ := e N
  refine ⟨_,h.test m k (c N) j y,?_⟩
  filter_upwards [p] with l z
  have f := z.2.shield false
  have s := slide_mp h.dim h.temp l 0 t
  refine ⟨(f.square g h.temp).pull s,(f.square (c N) h.temp).pull s,?_⟩
  unfold read transfer
  simp_rw [attach_diff]
  rw [sqV_pull (f.square ((c N).diff g) h.temp) s]
  exact (z.2.estimate z.1 h.temp ((c N).diff g) (d N)).trans q.le

end PureHeat.Charges
