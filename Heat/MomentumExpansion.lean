module

public import Heat.LabelExpansion
public import Heat.ScriptMean

/-! A finite powerset identity treats every momentum factor of a product. -/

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

namespace Term

def residual (p : Term d) (ht : 0 < T) : Alphabet d := fun a => fluctLap ht (p.nn a)

theorem residual_assembled (p : Term d) (ht : 0 < T) (J : Finset (Sites d))
    (P : Finset (Idx d)) : Assembled T 𝒜 (script (p.env J) P (p.residual ht)) := by
  rcases P.eq_empty_or_nonempty with rfl|⟨a,h⟩
  · unfold script
    simp only [prod_empty,mul_one]
    exact Assembled.env _
  apply script_assembled ht (p.env_bounded J) h (lap_center ht (p.nn a))
  rcases (P.erase a).eq_empty_or_nonempty with q|⟨c,k⟩
  · have m : P = {a} := by rw [← insert_erase h,q,insert_empty_eq]
    rw [m]
    have e : word (p.env J) {a} (p.residual ht) = lone (p.env J) T (p.rate a) a := by
      funext l x; simp [word,total,totalOf,script,jot,residual,fluctLap,lone,simple]
    rw [e]
    exact p.env_lone _ _
  · exact Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_,_,_,_,a,c,rfl,p.env_bounded J,h,(mem_erase.mp k).2,
        (mem_erase.mp k).1.symm,lap_center ht (p.nn a),lap_center ht (p.nn c)⟩))))

theorem momentum_assembled (p : Term d) (ht : 0 < T) (J : Finset (Sites d))
    (P : Finset (Idx d)) : Assembled T 𝒜 (script (p.env J) P p.letters) := by
  let q (s : Finset (Idx d)) := (∏ a ∈ P \ s, meanLap T (p.rate a))
  let E (s : Finset (Idx d)) := q s • script (p.env J) s (p.residual ht)
  have e : script (p.env J) P p.letters = ∑ s ∈ P.powerset, E s := by
    funext l i x
    have k (a : Idx d) : jot a (p.letters a) l i x =
        jot a (p.residual ht a) l i x + meanLap T (p.rate a) := by
      simp [jot,letters,lap,residual,fluctLap,deltaLap]
    have r (s : Finset (Finset (Idx d))) :
        (∑ v ∈ s, E v) l i x = ∑ v ∈ s, E v l i x := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp only [sum_insert ha,Pi.add_apply,ih]
    rw [r]
    simp only [E,q,Pi.smul_apply,smul_eq_mul,script,k]
    rw [prod_add,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  exact Assembled.sum E _ (fun s => (p.residual_assembled ht J s).scale _)

end Term

end PureHeat.Charges
