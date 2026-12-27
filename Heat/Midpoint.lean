module

public import Heat.Marginal

/-! Midpoint integral inequality in any finite product of real lines. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.PL


variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [MeasureSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [MeasureSpace F]

def Midpoint (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [MeasureSpace E] :=
  ∀ {f g h : E → ℝ}, Density f → Density g → Density h →
    (∀ x y, f x * g y ≤ h (half x y)^2) →
    (∫ x, f x)*(∫ x, g x) ≤ (∫ x, h x)^2

theorem carry (p : Midpoint E) (e : E ≃ₜ F) (v : ∀ f : F → ℝ, (∫ x, f (e x)) = ∫ x, f x)
    (k : ∀ (r s : ℝ) x y, e (r • x+s • y) = r • e x + s • e y) : Midpoint F := by
  intro f g h hf hg hh hr
  rw [← v f,← v g,← v h]
  refine p (hf.pull e k) (hg.pull e k) (hh.pull e k) ?_
  intro x y
  simp only [half,smul_add,k]
  simpa only [half,smul_add] using hr (e x) (e y)

theorem add_real [T2Space E] [FirstCountableTopology E] [LocallyCompactSpace E]
    [BorelSpace E] [SecondCountableTopology E] [SigmaFinite (volume : Measure E)]
    [IsLocallyFiniteMeasure (volume : Measure E)] (p : Midpoint E) : Midpoint (ℝ × E) := by
  intro f g h hf hg hh k
  have r (q : ℝ × E → ℝ) (hq : Density q) :
      (∫ x, q x) = ∫ x, proj q x :=
    integral_prod_symm _ (hq.cont.integrable_of_hasCompactSupport hq.compact)
  rw [r _ hf,r _ hg,r _ hh]
  exact p hf.proj hg.proj hh.proj fun x y =>
    line (hf.slice x) (hg.slice y) (hh.slice _) (fun a b => k (a,x) (b,y))

def addIndex (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ₜ (Fin (n+1) → ℝ) where
  toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.toEquiv
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  continuous_invFun := by
    exact (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

theorem by_dimension (n : ℕ) : Midpoint (Fin n → ℝ) := by
  induction n with
  | zero =>
    intro f g h _ _ _ k
    have e : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 :=
      Measure.pi_of_empty (fun _ => volume) _
    have r : half (0 : Fin 0 → ℝ) 0 = 0 := by simp [half]
    simpa only [e,integral_dirac,r] using k 0 0
  | succ n ih =>
    apply carry (add_real ih) (addIndex n)
    · exact fun f => (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.integral_comp' f
    · intro r s x y
      ext i
      exact Fin.cases rfl (fun _ => rfl) i

variable {X Y : Type*} [Fintype X] [Fintype Y]

def relabel (e : X ≃ Y) : (Y → ℝ) ≃ₜ (X → ℝ) where
  toFun f := f ∘ e
  invFun g := g ∘ e.symm
  left_inv f := by ext i;simp
  right_inv g := by ext i;simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

theorem relabel_int (e : X ≃ Y) (f : (X → ℝ) → ℝ) :
    (∫ y, f (relabel e y)) = ∫ x, f x :=
  (volume_measurePreserving_piCongrLeft (fun _ : Y => ℝ) e).symm.integral_comp' f

theorem leindler (X : Type*) [Fintype X] : Midpoint (X → ℝ) :=
  carry (by_dimension _) (relabel (Fintype.equivFin X)) (relabel_int _) (fun _ _ _ _ => rfl)

end PureHeat.PL
