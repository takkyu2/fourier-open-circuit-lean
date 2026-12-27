module

public import Heat.LabelProducts

/-! Peeling off a centered label reduces a singleton to its phase and gradients. -/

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

namespace Term

theorem env_more (p : Term d) (h : v ∉ J) (i : SitesOf l) (z : Env l) :
    p.env (insert v J) l i z = (p.label v).ev (z.2 (PL.recenter l i v)) * p.env J l i z := by
  rw [env,env,prod_insert h]; ring

theorem strip_labels (p : Term d) (h : v ∉ J) :
    ∀ᶠ l in volumes d, LabelTest (insert v J).card (p.strip J v) l := by
  filter_upwards [inject_sites (insert v J)] with l r
  constructor
  · intro i
    refine ⟨PL.recenter l i v,fun z => ?_⟩
    have a (w) (hw : w ∈ J) : PL.recenter l i w ≠ PL.recenter l i v := by
      intro e
      exact h ((r i (mem_insert_of_mem hw) (mem_insert_self _ _) e) ▸ hw)
    have m (q : Mark d) :
        p.strip J v l i (relabel (PL.recenter l i v) z q) =
          (p.label v).ev q * p.env J l i z - p.bias v * p.env J l i z := by
      simp only [strip,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,env_more p h,p.env_out a]
      simp [relabel,Product.resample]
    have k : Integrable (p.label v).ev (stream (Fin (2*d+1))) :=
      Integrable.of_bound (p.label v).meas.aestronglyMeasurable 1 (ae_of_all _ fun q =>
        (Real.norm_eq_abs _).trans_le ((p.label v).bd q))
    simp_rw [m]
    rw [integral_sub (k.mul_const _) (integrable_const _),integral_mul_const]
    simp [bias,SampleFn.avg]
  · intro j
    obtain ⟨s,a,b⟩ := few_anchors (insert v J) j
    refine ⟨s,a,fun i hi z q => ?_⟩
    simp only [strip,Pi.sub_apply,Pi.smul_apply,p.env_out (b i hi),
      p.env_out (J:=J) (fun w hw => b i hi w (mem_insert_of_mem hw))]

end Term

namespace Term

theorem env_lone (p : Term d) (J : Finset (Sites d)) (a : Idx d) :
    lone (p.env J) T (p.rate a) a ∈ testSpan T 𝒜 := by
  rcases (p.nn a).eq_or_lt with h|h
  · have e : lone (p.env J) T (p.rate a) a = 0 := by
      funext l x; simp [lone,simple,deltaLap,wave,meanLap,← h]
    rw [e]; exact Submodule.zero_mem _
  induction J using Finset.induction_on with
  | empty =>
    have e : p.env ∅ = p.ambient := by funext l i z; simp [env]
    rw [e]
    exact Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨1,p.ambient,_,a,rfl,p.ambient_bounded,h,Or.inl ⟨_,p.average_ambient⟩⟩))))
  | @insert v J hv ih =>
    have k : lone (p.strip J v) T (p.rate a) a ∈ testSpan T 𝒜 :=
      Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_,_,_,_,rfl,p.strip_small _ _,h,Or.inr ⟨_,p.strip_labels hv⟩⟩))))
    have e : lone (p.env (insert v J)) T (p.rate a) a =
        lone (p.strip J v) T (p.rate a) a + p.bias v • lone (p.env J) T (p.rate a) a := by
      funext l x
      simp only [lone,simple,strip,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Submodule.add_mem _ k (Submodule.smul_mem _ _ ih)

end Term

end PureHeat.Charges
