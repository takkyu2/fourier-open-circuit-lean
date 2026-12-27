module

public import Heat.CoverTest
public import Heat.LocalIdentity
public import Heat.RootStationary

/-! Unique volume-first limit of each ordered mixed correlation. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply

open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} [NeZero d] {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}
variable {h : Fin d → ℝ} {c : Coeff X} {W : ℝ → ℝ}

def readKernel (x h : Fin d → ℝ) (t : ℝ) (n : ℕ) (a : Sites d → ℝ) :=
  ∑ p : Fin d × Bool, localKernel (axes d) x h t n (0,p) a

theorem readKernel_cont (x h : Fin d → ℝ) (t : ℝ) (n : ℕ) :
    Continuous (readKernel x h t n) :=
  continuous_finsetSum _ fun _ _ => local_cont ..

theorem lifted_formula (l : Size d) (hd : dimensions d)
    (a : Heights (geometry l)) (ht : 0 < T)
    (x h : Fin d → ℝ) (p : 0 ≤ t) (k : t+2*eps ≤ n*step) :
    mixed T (geometry l) a.1 x h t =
      (∑ i, readKernel x h t n (PL.relativeTo l i a.1)) / Fintype.card (SitesOf l) := by
  rw [local_identity hd a.2 ht x h p k,Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro i _
  refine sum_congr rfl fun q _ => ?_
  have v := local_cover (PL.cover_shift l i) a.1 x h t (a.1 (PL.recenter l i 0)) n (0,q)
  rw [show project (PL.recenter l i) (0,q) = (i,q) by
    simp [project,PL.recenter,root_site]] at v
  exact v.symm

theorem entry_eq (hd : dimensions d) (ht : 0 < T)
    (x h : Fin d → ℝ) (p : 0 ≤ t) (k : t+2*eps ≤ n*step) (l : Size d) :
    entry l T x h t =
      ∫ a, readKernel x h t n (PL.centered (a.1 ∘ reduce l)) ∂angles l := by
  unfold entry
  simp_rw [fun a => lifted_formula l hd a ht x h p k]
  rw [integral_div,integral_finsetSum _ (fun i _ => PL.root_int l i (readKernel_cont x h t n))]
  simp_rw [PL.root_mean]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem entry_limit (hd : dimensions d) (ht : 0 < T)
    (x h : Fin d → ℝ) (p : 0 ≤ t) :
    ∃ y, Tendsto (fun l : Size d => entry l T x h t) (volumes d) (𝓝 y) := by
  obtain ⟨n,q⟩ := exists_nat_gt ((t+2*eps)/step)
  have k := ((div_lt_iff₀ step_pos).mp q).le
  simp_rw [entry_eq hd ht x h p k]
  exact PL.cylinder_limit _ (readKernel_cont x h t n)

end PureHeat.Reply
