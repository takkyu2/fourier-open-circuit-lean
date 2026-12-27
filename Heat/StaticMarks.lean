module

public import Heat.FlatLimit

/-! Finite-incidence resampling for the independent static marks. -/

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

def relabel (i : SitesOf l) (z : Env l) (q : Mark d) : Env l :=
  (z.1,Product.resample i (q,z.2))

theorem mark_mp (i : SitesOf l) :
    MeasurePreserving (Function.uncurry (relabel i))
      ((base l).prod (stream (Fin (2*d+1)))) (base l) := by
  have := prob_angles l
  have a := Product.resample_preserving
    (fun _ : SitesOf l => stream (Fin (2*d+1))) i
  exact ((MeasurePreserving.id (angles l)).prod
    (a.comp Measure.measurePreserving_swap)).comp
      (measurePreserving_prodAssoc _ _ _)

structure LabelTest (n : ℕ) (R : Weights d) (l : Size d) : Prop where
  centered : ∀ i, ∃ j, ∀ z, (∫ q, R l i (relabel j z q) ∂stream (Fin (2*d+1))) = 0
  rare : ∀ j, ∃ s : Finset (SitesOf l), s.card ≤ n ∧
    ∀ i, i ∉ s → ∀ z q, R l i (relabel j z q) = R l i z

theorem LabelTest.block (a : LabelTest n R l) (w : Minor M R)
    {r : Fin N → SitesOf l} (h : Function.Injective r) :
    ms (base l) (fun z => ∑ k, R l (r k) z) ≤ (N:ℝ) * (n * M^2) := by
  have u (i) := ae_of_all (base l) (w.size l i)
  have g (i) := bounded_lp (w.meas l i) (u i)
  conv => rhs;rw [← Fintype.card_fin N]
  refine row_est (sq_nonneg _) (g:=fun k => R l (r k)) (fun k => g _)
    (fun k => bounded_ms (u _)) ?_
  intro k
  obtain ⟨j,y⟩ := a.centered (r k)
  obtain ⟨s,b,c⟩ := a.rare j
  refine ⟨univ.filter (fun i => r i ∈ s),
    (card_le_card_of_injOn r (fun _ hi => (mem_filter.mp hi).2) h.injOn).trans b,?_⟩
  intro i hi
  have p := resample_bound (mark_mp j) (w.meas l (r i)) (g _) (w.meas l (r k))
    (ae_of_all _ y) (u _) (le_refl (0:ℝ)) (ae_of_all _ fun z => ae_of_all _ fun q => by
      rw [c (r i) (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)),sub_self,abs_zero])
  rw [zero_mul,abs_nonpos_iff] at p
  exact Eq.trans (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)) p


theorem labels_disperse (hd : dimensions d) (w : Minor M R)
    (p : ∀ᶠ l in volumes d, LabelTest n R l) :
    Disperses R := by
  refine ⟨n * M^2,fun N _ => ?_⟩
  obtain ⟨r,a⟩ := distinct_offsets hd N
  refine ⟨r,?_⟩
  filter_upwards [p,a] with l h g
  exact fun i => h.block w (g i)

end PureHeat.Charges
