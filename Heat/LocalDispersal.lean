module

public import Heat.PermuteWeight

/-! Removing a local, centered gradient dependence by averaging its translated coefficients. -/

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

open PL

def flat (u : Size d → ℝ) : Weights d := fun l _ _ => u l

def rooted (F : LocalGradient d) : Weights d :=
  fun _ i z => F.factor i z.1.1

theorem Minor.minus (m : Minor M R) (q : Minor C S) : Minor (M+C) (R-S) := by
  refine ⟨add_nonneg m.nn q.nn,fun l i => (m.meas l i).sub (q.meas l i),?_⟩
  exact fun l i z => (abs_sub _ _).trans (add_le_add (m.size l i z) (q.size l i z))

theorem local_minor (F : LocalGradient d) :
    ∃ M, Minor M (rooted F) ∧ Minor M (flat F.avgAt) := by
  let f : C(Relative d, ℝ) := ⟨fun x => F.eval x.1,F.cont.comp continuous_subtype_val⟩
  have p : Minor ‖f‖ (rooted F) :=
    ⟨norm_nonneg _,fun l i =>
      (F.cont_factor i).measurable.comp (measurable_subtype_coe.comp measurable_fst),
      fun l i z => by
        rw [← Real.norm_eq_abs]
        exact f.norm_coe_le_norm (relative _ ((cover_shift l i).short z.1.2))⟩
  refine ⟨_,p,norm_nonneg _,fun _ _ => measurable_const,?_⟩
  intro l _ _
  have := prob_angles l
  change |F.avgAt l| ≤ _
  rw [LocalGradient.avgAt,← root_mean l 0,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (fun x =>
    f.norm_coe_le_norm (relative _ ((cover_shift l 0).short x.2)))) |>.trans (by simp)

theorem distinct_offsets (hd : dimensions d) (N : ℕ) :
    ∃ r : Fin N → Sites d,
      ∀ᶠ l in volumes d, ∀ i : SitesOf l, Function.Injective (fun n => i - reduce l (r n)) := by
  let f : Fin N → Sites d := fun n _ => n.val
  have p : Function.Injective (fun n => (false,f n)) := by
    intro n m e
    have k := congrArg (fun y : Idx d => y.2 (direction hd).some) e
    exact Fin.ext (Int.ofNat_injective k)
  refine ⟨f,?_⟩
  filter_upwards [eventually_embed p] with l h
  intro i n m e
  have k : reduce l (f n) = reduce l (f m) := sub_right_injective e
  exact h i (Prod.ext rfl (congrArg (· + i) k))

theorem local_disperses (hd : dimensions d) (F : LocalGradient d) :
    Disperses (rooted F - flat F.avgAt) := by
  refine ⟨8 * Real.exp F.price,fun N hn => ?_⟩
  obtain ⟨r,a⟩ := distinct_offsets hd N
  refine ⟨r,?_⟩
  filter_upwards [a] with l k
  intro i
  let b := fun n => i - reduce l (r n)
  have p : MeasurePreserving Prod.fst (base l) (angles l) := measurePreserving_fst
  have q := ms_push p ((F.cont_block b).measurable.comp measurable_subtype_coe)
  exact q.le.trans (F.block_bound (k i) hn)

end PureHeat.Charges
