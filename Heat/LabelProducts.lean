module

public import Heat.Ambient

/-! Location counts and bounded centered label factors. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {D H : Panel d} {P Q : Finset (Idx d)} {U : Finset (Tape d)}
  {a c : Idx d} {R S : Weights d} {φ : Alphabet d} {b : Bool} {e : Wire l}

variable {v : Sites d}

theorem inject_sites (J : Finset (Sites d)) :
    ∀ᶠ l in volumes d, ∀ i, Set.InjOn (PL.recenter l i) (J : Set (Sites d)) := by
  filter_upwards [eventually_distinct (ports J)] with l h
  intro i a ha b hb e
  have k : (false,a) = (false,b) := h i
    (mem_product.mpr ⟨mem_univ _,ha⟩) (mem_product.mpr ⟨mem_univ _,hb⟩) (Prod.ext rfl e)
  exact congrArg Prod.snd k

theorem few_anchors (J : Finset (Sites d)) (i : SitesOf l) :
    ∃ s : Finset (SitesOf l), s.card ≤ J.card ∧
      ∀ k, k ∉ s → ∀ v ∈ J, PL.recenter l k v ≠ i := by
  refine ⟨J.image (fun v => i - reduce l v),card_image_le,fun k hk v hv e => ?_⟩
  exact hk (mem_image.mpr ⟨v,hv,by rw [← e];simp [PL.recenter]⟩)

def SampleFn.avg {A : Type} [MeasurableSpace A] (f : SampleFn A) (μ : Measure A) :=
  ∫ x, f.ev x ∂μ

theorem SampleFn.average_bound {A : Type} [MeasurableSpace A] (f : SampleFn A)
    (μ : Measure A) [IsProbabilityMeasure μ] : |f.avg μ| ≤ 1 := by
  rw [avg,← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (f:=f.ev)
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (f.bd _)))

namespace Term

def bias (p : Term d) (v : Sites d) := (p.label v).avg (stream (Fin (2*d+1)))

def strip (p : Term d) (J : Finset (Sites d)) (v : Sites d) : Weights d :=
  p.env (insert v J) - p.bias v • p.env J

theorem strip_small (p : Term d) (J : Finset (Sites d)) (v : Sites d) :
    Minor (1+1) (p.strip J v) := by
  apply (p.env_bounded _).minus
  exact ⟨zero_le_one,fun l i => measurable_const.mul ((p.env_bounded J).meas l i),
    fun l i z => prod_small ((p.label v).average_bound _) ((p.env_bounded J).size l i z)⟩

theorem env_out (p : Term d) (r : ∀ v ∈ J, PL.recenter l i v ≠ h)
    (z : Env l) (q : Mark d) : p.env J l i (relabel h z q) = p.env J l i z := by
  unfold env
  refine congrArg (p.ambient l i z * ·) (prod_congr rfl fun v hv => ?_)
  simp [relabel,Product.resample,r v hv]

end Term

end PureHeat.Charges
