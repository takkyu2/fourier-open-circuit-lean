module

public import Heat.Replicas
public import Heat.Reachable

/-! Exact transfer of expectations between grid coordinates and replicated products. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


open PureHeat.Lattice Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : ℕ} {b : Moves X d} {c : Moves Y d}
    {k l : Size d} {e : X ≃ Y}

theorem relabel_grad (he : ∀ j i, e (b j i) = c j (e i)) (x : Y → ℝ) :
    gradientWeight b (x ∘ e) = gradientWeight c x := by
  simp only [gradientWeight,gap,Function.comp_apply,he]
  exact Equiv.prod_comp e (fun i => ∏ j, edge (x (c j i)-x i))

theorem relabel_anchor (he : ∀ j i, e (b j i) = c j (e i)) (i : X) (x : Y → ℝ) :
    regularized b i (x ∘ e) = regularized c (e i) x := by
  simp only [regularized,anchored,pin,prod_singleton,Function.comp_apply,relabel_grad he]

theorem relabel_mean {w f : (X → ℝ) → ℝ} {v g : (Y → ℝ) → ℝ}
    (e : X ≃ Y) (h : ∀ x, w (x ∘ e) = v x) (p : ∀ x, f (x ∘ e) = g x) :
    mean w f = mean v g := by
  rw [mean,mean,Z,Z,← relabel_int e w,← relabel_int e (fun x => w x * f x)]
  have y (x : Y → ℝ) : relabel e x = x ∘ e := rfl
  simp only [y,h,p]

theorem sep_weight (k l : Size d) :
    anchored (separate k l) (bases k l) = replica (SitesOf k) (regularized (geometry l) 0) := by
  ext x
  simp only [regularized,anchored,pin,bases,replica,gradientWeight,Fintype.prod_prod_type,
    Finset.prod_product,prod_singleton,prod_mul_distrib]
  rfl

theorem con_weight (k l : Size d) (x : SitesOf (multiple k l) → ℝ) :
    anchored (connected k l) {0} (x ∘ pack k l) = regularized (geometry (multiple k l)) 0 x := by
  simpa only [regularized,pack_zero] using relabel_anchor (e:=pack k l) (fun j a => step_pack j a) 0 x

theorem Based.law {S : Finset X} (h : Based b S) : Law (anchored b S) := by
  apply anchored_law
  apply h
  · intro i hi
    exact ⟨1,fun x _ hx => (hx i hi).le⟩
  · rintro i ⟨C,p⟩ j
    refine ⟨C+1,fun x hx a => ?_⟩
    have y := abs_sub_le (x (b j i)) (x i) 0
    simp only [sub_zero] at y
    linarith [p x hx a,hx j i]

theorem sep_total (k l : Size d) {f : (SitesOf l → ℝ) → ℝ} (hf : Continuous f) :
    mean (anchored (separate k l) (bases k l)) (joint (SitesOf k) f) =
      Fintype.card (SitesOf k) * mean (regularized (geometry l) 0) f := by
  have h := (sep_based k l).law
  rw [sep_weight] at h ⊢
  exact joint_mean (regularized_law _ _) h hf

end PureHeat.PL
