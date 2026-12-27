module

public import Heat.Balanced
public import Heat.RayPair

/-! Edge exchange and composition of transpositions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Ergodic

open Gate Classical Charges Circuit Product Gibbs Stats
variable {X E : Type} {w : Wiring X E} {e : E} {T s t : ℝ} {F : Config X E → ℝ}
  {i j k : Port X} {H K : Coeff X → ℝ}

def Unchanged (T : ℝ) (F : Config X E → ℝ) (σ : Equiv.Perm (Port X)) :=
  ∀ H, Ray H → read T F (fun z => H (z ∘ σ)) = read T F H

def Switch (T : ℝ) (F : Config X E → ℝ) (i j : Port X) :=
  Unchanged T F (Equiv.swap i j)

theorem Balanced.switch [Countable X] [Countable E] (b : Balanced T w F) (e : E) :
    Switch T F (A w e) (B w e) := by
  intro H h
  obtain ⟨G,f,y,c,r,u,z⟩ := h.split (ab w e)
  have v := (b.test y c).pair_id b.temp (u.exchange r)
  have o (x : Coeff X) : G (x ∘ Equiv.swap (A w e) (B w e)) = G x :=
    c _ _ fun k a b => by rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne a b]
  unfold read
  simp only [z,o,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,← mul_assoc]
  exact v

variable {σ τ : Equiv.Perm (Port X)}

theorem Unchanged.compose (a : Unchanged T F σ) (b : Unchanged T F τ) :
    Unchanged T F (σ.trans τ) := fun _ h =>
  (b _ (h.rename σ)).trans (a _ h)

theorem Switch.self (T : ℝ) (F : Config X E → ℝ) (i : Port X) : Switch T F i i := by
  rw [Switch,Equiv.swap_self]
  exact fun _ _ => rfl

theorem Switch.flip (p : Switch T F i j) : Switch T F j i := by
  rwa [Switch,Equiv.swap_comm]

theorem Switch.chain (r : Switch T F i j)
    (q : Switch T F j k) : Switch T F i k := by
  by_cases z : i = k
  · exact z ▸ Switch.self T F i
  by_cases e : i = j
  · rwa [e]
  by_cases f : j = k
  · rwa [← f]
  have m : ((Equiv.swap i j).trans (Equiv.swap j k)).trans (Equiv.swap i j) =
      Equiv.swap i k := by
    apply Equiv.ext
    intro r
    by_cases h : r = i
    · rw [h];simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm z) (Ne.symm f)]
    by_cases g : r = j
    · rw [g];simp [Equiv.swap_apply_of_ne_of_ne e z,Equiv.swap_apply_of_ne_of_ne (Ne.symm e) f]
    by_cases m : r = k
    · rw [m];simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm z) (Ne.symm f)]
    · simp [Equiv.swap_apply_of_ne_of_ne h g,Equiv.swap_apply_of_ne_of_ne g m,
        Equiv.swap_apply_of_ne_of_ne h m]
  rw [Switch,← m]
  exact (Unchanged.compose r q).compose r

end PureHeat.Ergodic
