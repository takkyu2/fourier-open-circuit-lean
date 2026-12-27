module

public import Heat.GradientAverage

/-! Convergence to a constant coefficient by the unique rectangular height limit. -/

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

def unity (d : ℕ) : Weights d := flat (fun _ => 1)
theorem minor_unity (d : ℕ) : Minor 1 (unity d) :=
  ⟨zero_le_one,fun _ _ => measurable_const,fun _ _ _ => (abs_of_pos one_pos).le⟩

theorem sqV_mul (T : ℝ) (c : ℝ) (F : Box l → ℝ) :
    sqV T (fun x => c*F x) = c^2 * sqV T F := by
  rw [sqV,sqV,ms_const_mul,mul_div_assoc]

theorem Invariant.scalar_limit (h : Invariant T X) (e : InL2 T Y)
    (b : ∀ᶠ l in volumes d, sqV T (Y l) ≤ B)
    {r : Size d → ℝ} (q : Tendsto r (volumes d) (𝓝 K)) :
    Same T X (fun l x => r l * Y l x) (K • Y) := by
  apply Same.of_minus _ h.square (e.mono (fun l z => z.scale (r l))) (e.mul K)
  apply h.null
  intro δ k
  refine ⟨_,Same.refl _ _ _,?_⟩
  have u := ((q.sub_const K).pow 2).mul_const B
  rw [sub_self,zero_pow (by norm_num : 2 ≠ 0),zero_mul] at u
  filter_upwards [e,b,u.eventually (gt_mem_nhds k)] with l a t w
  refine ⟨(a.scale (r l)).minus (a.scale K),?_⟩
  change sqV T (fun x => r l*Y l x - K*Y l x) ≤ _
  simp_rw [← sub_mul,sqV_mul]
  exact (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans (le_of_lt w)

theorem flat_eq (r : Size d → ℝ) (a : Idx d) (f : ℝ → ℝ) :
    simple (flat r) a f = fun l x => r l * simple (unity d) a f l x := by
  funext l x
  simp only [simple,flat,unity,one_mul,Finset.mul_sum]

theorem Invariant.freeze (h : Invariant T X) (F : PL.LocalGradient d)
    (g : Centered T v) (a : Idx d) :
    ∃ K : ℝ, Same T X (Charges.simple (rooted F) a v.eval)
      (K • Charges.simple (unity d) a v.eval) := by
  have : NeZero d := ⟨by have := h.dim;unfold dimensions at this;omega⟩
  obtain ⟨K,p⟩ := PL.cylinder_limit F.eval F.cont
  refine ⟨K,(h.average_gradient F g a).trans ?_⟩
  rw [flat_eq]
  exact h.scalar_limit ((minor_unity d).simple h.temp a v)
    (Eventually.of_forall ((g.zeroMean h.temp).budget h.temp (minor_unity d) a)) p

end PureHeat.Charges
