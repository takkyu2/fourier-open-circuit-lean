module

public import Heat.Leindler

/-! Continuous compact marginals with convex positive sets. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

def slice (f : ℝ × E → ℝ) (x : E) (r : ℝ) := f (r,x)
def proj (f : ℝ × E → ℝ) (x : E) := ∫ r, slice f x r

variable {f : ℝ × E → ℝ}

theorem Density.slice (hf : Density f) (x : E) : Density (PL.slice f x) := by
  refine ⟨hf.cont.comp (continuous_id.prodMk continuous_const), fun _ => hf.nn _,?_,?_⟩
  · refine HasCompactSupport.intro (hf.compact.isCompact.image continuous_fst) ?_
    intro r hr
    by_contra e
    exact hr ⟨(r,x),subset_tsupport f (show (r,x) ∈ Function.support f from e),rfl⟩
  · intro a ha b hb u v hu hv s
    have e := hf.shape (x:=(a,x)) ha (y:=(b,x)) hb hu hv s
    change 0 < f (u • a + v • b,u • x + v • x) at e
    rw [← add_smul,s,one_smul] at e
    exact e

theorem Density.proj_pos (hf : Density f) (x : E) :
    0 < proj f x ↔ ∃ r, 0 < f (r,x) := by
  have s := hf.slice x
  constructor
  · intro p
    by_contra! e
    have z : proj f x ≤ 0 := integral_nonpos e
    exact p.not_ge z
  · rintro ⟨r,p⟩
    exact s.cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero s.compact s.nn
      (x:=r) p.ne'

variable [T2Space E] [FirstCountableTopology E] [LocallyCompactSpace E]

theorem Density.proj (hf : Density f) : Density (PL.proj f) := by
  refine ⟨?_,fun x => integral_nonneg fun r => hf.nn _,?_,?_⟩
  · have eq : PL.proj f = (fun x => ∫ r in Prod.fst '' tsupport f, PL.slice f x r) := by
      ext x
      apply Eq.symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_
      by_contra e
      exact hr ⟨(r,x),subset_tsupport f (show (r,x) ∈ Function.support f from e),rfl⟩
    rw [eq]
    exact continuous_parametric_integral_of_continuous (f:=PL.slice f)
      (hf.cont.comp continuous_swap) (hf.compact.isCompact.image continuous_fst)
  · refine HasCompactSupport.intro (hf.compact.isCompact.image continuous_snd) ?_
    intro x hx
    have p : 0 ≤ PL.proj f x := integral_nonneg fun r => hf.nn _
    by_contra e
    obtain ⟨r,y⟩ := (hf.proj_pos x).mp (p.lt_of_ne (Ne.symm e))
    exact hx ⟨(r,x),subset_tsupport f (show (r,x) ∈ Function.support f from y.ne'),rfl⟩
  · intro x hx y hy u v hu hv s
    obtain ⟨r,p⟩ := (hf.proj_pos x).mp hx
    obtain ⟨t,q⟩ := (hf.proj_pos y).mp hy
    exact (hf.proj_pos _).mpr ⟨u • r + v • t,
      hf.shape (x:=(r,x)) p (y:=(t,y)) q hu hv s⟩

omit [T2Space E] [FirstCountableTopology E] [LocallyCompactSpace E] in
theorem Density.pull {f : F → ℝ} (hf : Density f) (e : E ≃ₜ F)
    (k : ∀ (r s : ℝ) x y, e (r • x+s • y) = r • e x + s • e y) :
    Density (f ∘ e) := by
  refine ⟨hf.cont.comp e.continuous,fun _ => hf.nn _,hf.compact.comp_homeomorph e,?_⟩
  intro x hx y hy r s hr hs eq
  change 0 < f (e (r • x+s • y))
  rw [k]
  exact hf.shape (x:=e x) hx (y:=e y) hy hr hs eq

end PureHeat.PL
