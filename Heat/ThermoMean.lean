module

public import Heat.LocalProbe

/-! Spatial mean comparison with a common multiple, uniform in the replication counts. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL.Probe


open PureHeat.Lattice Classical
variable {d : ℕ} (f : Probe d) {k l : Size d} {s : ℝ}

def spatial (l : Size d) := mean (regularized (geometry l) 0) (f.total (geometry l)) /
  Fintype.card (SitesOf l)

theorem sep_sum (k l : Size d) :
    f.total (separate k l) = joint (SitesOf k) (f.total (geometry l)) := by
  ext x
  rw [total,joint,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun i _ =>
    (f.covariant (b:=geometry l) (q:=separate k l) (fun z => (a,z))
      (fun _ _ => rfl) i x).symm

theorem con_sum (k l : Size d) (x : SitesOf (multiple k l) → ℝ) :
    f.total (connected k l) (x ∘ pack k l) = f.total (geometry (multiple k l)) x := by
  rw [total,total,← Equiv.sum_comp (pack k l)
    (fun i => f.read (geometry (multiple k l)) i x)]
  exact sum_congr rfl fun i _ =>
    f.covariant (b:=connected k l) (q:=geometry (multiple k l))
      (pack k l) step_pack i x

theorem sep_eq (k l : Size d) :
    mean (anchored (separate k l) (bases k l)) (f.total (separate k l)) =
      (Fintype.card (Blocks k l) : ℝ)* f.spatial l := by
  rw [f.sep_sum,sep_total k l (f.continuous_total _),spatial,Fintype.card_prod,Nat.cast_mul]
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem con_eq (k l : Size d) :
    mean (anchored (connected k l) {0}) (f.total (connected k l)) =
      (Fintype.card (Blocks k l) : ℝ)* f.spatial (multiple k l) := by
  rw [relabel_mean (pack k l) (con_weight k l) (f.con_sum k l),spatial,
    Fintype.card_congr (pack k l),mul_div_cancel₀ _ (by positivity)]

theorem common [NeZero d] (k l : Size d) (hs : 0 ≤ s) :
    s * |f.spatial l - f.spatial (multiple k l)| ≤
      2*(overhead l + 2*boundary l + f.price*s^2) + s*f.bound*boundary l := by
  have a : ∃ j, bases k l ⊆ rim k l j := by
    refine ⟨0,?_⟩
    rintro ⟨u,v⟩ hv
    have r : v = 0 := mem_singleton.mp (mem_product.mp hv).2
    exact mem_rim.mpr (.inl (by rw [r];rfl))
  have p : ∃ j, ({0} : Finset (Blocks k l)) ⊆ rim k l j := by
    exact ⟨0,singleton_subset_iff.mpr (mem_rim.mpr (.inl rfl))⟩
  have h := (rewire k l).compare a p (sep_based _ _).law (con_based _ _).law
    (sep_joined k l).chain (con_joined k l).chain (f.continuous_total _)
    (f.continuous_total _) (f.total_cost _) (f.total_cost _) (f.wire_gap (rewire k l)) hs
  rw [f.sep_eq,f.con_eq,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    rim_count,rim_cost] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (Blocks k l))
  linarith

end PureHeat.PL.Probe
