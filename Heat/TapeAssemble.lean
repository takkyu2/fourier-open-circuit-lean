module

public import Heat.TermSlope
public import Heat.MomentumExpansion

/-! One canceled internal coordinate yields an admissible term. -/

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

theorem residue_center (ht : 0 < T) {f : Gas l → ℝ} (h : Residue b B f) :
    Integrable f (law T l) ∧ (∫ x, f x ∂law T l) = 0 := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have k := h.bound ht (f:=fun _ => 1) measurable_const (memLp_const 1) (le_refl (0:ℝ))
    (by intros; simp)
  simp only [cov,one_mul,zero_mul,abs_nonpos_iff] at k
  exact ⟨(h.lp ht).integrable (by norm_num),k⟩

theorem tape_assembled (ht : 0 < T) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (m : ∀ l i, Measurable (D l i)) (w : ∀ l, Tame K (total D l))
    (a : ∀ᶠ l in volumes d, ∀ i z, Residue b B (fiber (D l i) z)) : Assembled T 𝒜 D := by
  refine ⟨D,0,?_,a.mono fun l p i z => residue_center ht (p i z),by simp⟩
  suffices tapeTest (total D) from
    Submodule.subset_span (Or.inr (Or.inr (Or.inl this)))
  refine ⟨D,b,B,K,K,rfl,hb,hk,hk,?_⟩
  filter_upwards [a] with l p
  refine ⟨⟨m l,fun z => ⟨fun i => p i z,hk,?_⟩⟩,w l⟩
  intro e x q hx hq
  exact (w l z b e _ _ 1 (put_close b e hx hq)).trans_eq (mul_one _)

theorem tame_difference {f g : Box l → ℝ} (p : Tame K f) (q : Tame M g) (c : ℝ) :
    Tame (K+|c| * M) (f-c • g) := by
  intro z b e x y r h
  simp only [fiber,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [sub_sub_sub_comm,← mul_sub,add_mul,mul_assoc]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (p z b e x y r h)
    (mul_le_mul_of_nonneg_left (q z b e x y r h) (abs_nonneg _))

theorem total_minus (D H : Panel d) : total (D-H) = total D - total H := by
  funext l x; simp [total,totalOf,sum_sub_distrib]

end PureHeat.Charges
