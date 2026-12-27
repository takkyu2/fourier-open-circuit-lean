module

public import Heat.Weave

/-! Only boundedly many translates contribute to the conditional variance. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

def front (J : Finset (Sites d)) (i : SitesOf l) : Set (SitesOf l) :=
  PL.recenter l i '' (J : Set (Sites d))

theorem few_front (J : Finset (Sites d)) (i : SitesOf l) :
    ∃ s : Finset (SitesOf l), s.card ≤ J.card * J.card ∧
      ∀ k, k ∉ s → Disjoint (front J i) (front J k) := by
  refine ⟨(J ×ˢ J).image (fun v => PL.recenter l i v.1 - reduce l v.2),
    card_image_le.trans (card_product ..).le,fun k hk => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,e⟩
  exact hk (mem_image.mpr ⟨(v,w),mem_product.mpr ⟨hv,hw⟩,by
    change PL.recenter l i v - reduce l w = k
    rw [← e]; simp [PL.recenter]⟩)

structure Cent (T B : ℝ) (J : Finset (Sites d)) (W : Window l) : Prop where
  meas : ∀ i, Measurable (W i)
  size : ∀ i x, safe x.2 → |W i x| ≤ B
  mean : ∀ z i, (∫ x, W i (z,x) ∂law T l) = 0
  reads : ∀ z i, Reads (front J i) (fiber (W i) z)

theorem Cent.sq (h : Cent T B J W) (ht : 0 < T) : Square T (totalOf W) :=
  Square.total ht h.meas h.size

theorem Cent.bound (h : Cent T B J W) (ht : 0 < T) :
    sqV T (totalOf W) ≤ (↑(J.card * J.card:ℕ):ℝ) * B^2 := by
  refine sqV_uniform ht (h.sq ht) fun z => ?_
  have := prob_eq (SitesOf l) (Wire l) ht
  have m (i : SitesOf l) : Measurable (fiber (W i) z) :=
    (h.meas i).comp (measurable_const.prodMk measurable_id)
  have b (i : SitesOf l) : ∀ᵐ x ∂law T l, |fiber (W i) z x| ≤ B :=
    (gas_safe ht l).mono fun x hx => h.size i (z,x) hx
  refine row_est (g:=fun i => fiber (W i) z) (sq_nonneg _)
    (fun i => bounded_lp (m i) (b i)) (fun i => bounded_ms (b i)) (fun i => ?_)
  obtain ⟨s,p,a⟩ := few_front J i
  refine ⟨s,p,fun k hk => ?_⟩
  rw [Reads.factor ht (h.reads z i) (h.reads z k) (m i) (m k) (a k hk)]
  simp only [fiber,h.mean,zero_mul]

end PureHeat.Charges
