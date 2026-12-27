module

public import Heat.ChargeDecomposition

/-! Independence of arbitrary disjoint local sections at fixed environmental data. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

section
variable {I : Type} {A : Type} [MeasurableSpace A]

def weave (s : Set I) (z : (I → A) × (I → A)) : I → A :=
  fun i => if i ∈ s then z.1 i else z.2 i

theorem weave_mp (μ : I → Measure A) [∀ i, IsProbabilityMeasure (μ i)] (s : Set I) :
    MeasurePreserving (weave s) ((Measure.infinitePi μ).prod (Measure.infinitePi μ))
      (Measure.infinitePi μ) := by
  have m : Measurable (weave (A:=A) s) :=
    Measurable.of_eval fun i => by
      by_cases a : i ∈ s <;> simp only [weave,a,ite_true,ite_false] <;> fun_prop
  refine ⟨m,Measure.eq_infinitePi μ ?_⟩
  intro w t ht
  have h : MeasurableSet (Set.pi (w : Set I) t) :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun k _ => ht k)
  have e : weave s ⁻¹' Set.pi (w : Set I) t =
      Set.pi (↑(w.filter (· ∈ s)) : Set I) t ×ˢ Set.pi (↑(w.filter (· ∉ s)) : Set I) t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, mem_coe,mem_filter,weave]
    constructor
    · intro p
      exact ⟨fun i hi => by simpa [hi.2] using p i hi.1,
             fun i hi => by simpa [hi.2] using p i hi.1⟩
    · intro p i hi
      split_ifs with a
      · exact p.1 i ⟨hi,a⟩
      · exact p.2 i ⟨hi,a⟩
  rw [Measure.map_apply m h,e,Measure.prod_prod,
    Measure.infinitePi_pi μ (fun k _ => ht k),Measure.infinitePi_pi μ (fun k _ => ht k)]
  exact Finset.prod_filter_mul_prod_filter_not w (· ∈ s) _

end


def graft (s : Set (SitesOf l)) (z : Gas l × Gas l) : Gas l :=
  ((weave s (z.1.1.1,z.2.1.1),weave s (z.1.1.2,z.2.1.2)),
    weave (Prod.fst ⁻¹' s) (z.1.2.1,z.2.2.1),weave (Prod.fst ⁻¹' s) (z.1.2.2,z.2.2.2))

theorem graft_mp (ht : 0 < T) (s : Set (SitesOf l)) :
    MeasurePreserving (graft s) ((law T l).prod (law T l)) (law T l) := by
  have := Gate.prob ht
  have p := weave_mp (fun _ => Gate.law T) s
  have a : MeasurePreserving (weave (Prod.fst ⁻¹' s))
      ((stream (Wire l)).prod (stream (Wire l))) (stream (Wire l)) := weave_mp (fun _ : Wire l => coin) (Prod.fst ⁻¹' s)
  exact Product.combine (Product.combine p p) (Product.combine a a)

def Reads (s : Set (SitesOf l)) (F : Gas l → ℝ) :=
  ∀ x y : Gas l, (∀ i ∈ s, x.1.1 i = y.1.1 i ∧ x.1.2 i = y.1.2 i) →
    (∀ e : Wire l, e.1 ∈ s → x.2.1 e = y.2.1 e ∧ x.2.2 e = y.2.2 e) → F x = F y


theorem Reads.factor {s r : Set (SitesOf l)} {F G : Gas l → ℝ} (ht : 0 < T)
    (p : Reads s F) (q : Reads r G) (m : Measurable F) (n : Measurable G)
    (a : Disjoint s r) :
    cov (law T l) F G = (∫ x, F x ∂law T l) * ∫ x, G x ∂law T l := by
  have := prob_eq (SitesOf l) (Wire l) ht
  unfold cov
  rw [← expect_push (graft_mp ht s) (show Measurable (fun z => F z * G z) from m.mul n),← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => congrArg₂ (· * ·) (p _ _ ?_ ?_) (q _ _ ?_ ?_))
  · intro i hi; simp only [graft,weave,ite_eq_left hi,and_self]
  · intro e he; simp only [graft,weave,Set.mem_preimage,ite_eq_left he,and_self]
  · intro i hi
    have k : i ∉ s := fun h => Set.disjoint_left.mp a h hi
    simp only [graft,weave,ite_eq_right k,and_self]
  · intro e he
    have k : e.1 ∉ s := fun h => Set.disjoint_left.mp a h he
    simp only [graft,weave,Set.mem_preimage,ite_eq_right k,and_self]

end PureHeat.Charges
