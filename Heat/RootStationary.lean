module

public import Heat.WeakAngles

/-! Every translated height environment gives the same finite-volume expectation. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL

open PureHeat.Lattice
variable {d : ℕ}

theorem cover_shift (l : Size d) (i : SitesOf l) : Cover (geometry l) (recenter l i) := by
  intro j v
  unfold recenter
  rw [covers l j]
  exact add_right_comm _ _ _

theorem relative_move (l : Size d) (i j : SitesOf l) (x : SitesOf l → ℝ) (u : ℝ) :
    relativeTo l i (move j u x) = relativeTo l i x := by
  ext v
  simp [relativeTo,centered,move]

theorem root_mean (l : Size d) (i : SitesOf l) (F : (Sites d → ℝ) → ℝ) :
    (∫ x, F (relativeTo l i x.1) ∂angles l) = ∫ x, F (centered (x.1 ∘ reduce l)) ∂angles l := by
  have s : recenter l 0 = reduce l := by ext; simp [recenter]
  have q (i : SitesOf l) : (∫ x, F (relativeTo l i x.1) ∂angles l) =
      mean (regularized (geometry l) i) (fun x => F (relativeTo l i x)) := by
    rw [angular_reg l (fun x => F (relativeTo l i x)) (fun x t => by rw [relative_move]),
      reg_mean _ 0 i (fun x => F (relativeTo l i x)) (fun x t => by rw [relative_move])]
  let e := Equiv.addRight i
  have he (j k) : e (geometry l j k) = geometry l j (e k) := add_right_comm k _ _
  have v := relabel_mean e (relabel_anchor he 0) (f:=fun x => F (relativeTo l 0 x))
    (g:=fun x => F (relativeTo l i x)) (fun x => by
      simp only [relativeTo,s]; rfl)
  rw [show e 0 = i from zero_add i] at v
  have w := (q i).trans (v.symm.trans (q 0).symm)
  simpa only [relativeTo,s] using w

theorem root_int (l : Size d) (i : SitesOf l) {F : (Sites d → ℝ) → ℝ} (hF : Continuous F) :
    Integrable (fun x => F (relativeTo l i x.1)) (angles l) := by
  let f : C(Relative d, ℝ) := ⟨fun x => F x.1,hF.comp continuous_subtype_val⟩
  have m : Continuous (fun x : Heights (geometry l) => F (relativeTo l i x.1)) :=
    hF.comp (continuous_pi fun v => ((continuous_apply (recenter l i v)).comp
      continuous_subtype_val).sub ((continuous_apply (recenter l i 0)).comp continuous_subtype_val))
  exact Integrable.of_bound m.aestronglyMeasurable ‖f‖ (ae_of_all _ fun x =>
    f.norm_coe_le_norm (relative _ ((cover_shift l i).short x.2)))

end PureHeat.PL
