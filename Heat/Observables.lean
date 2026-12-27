module

public import Heat.Arrival

/-! Both physical components, including the fragments of the first and last collisions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R : ℝ}
  {z : PhaseSpace X d} {i : Port X}

variable [Fintype X] {U m : ℝ} {T : X → ℝ}

theorem seen_L2 (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (i : Port X) : MemLp (seen b a t i) 2 (conditional U T b a) := by
  obtain ⟨r,_,e⟩ := seen_mix hd ha t i
  rw [funext e]
  exact ((cut_L2 hd ha g ht.left i).const_mul _).add ((cut_L2 hd ha g ht.right i).const_mul _)

theorem heat_L2 (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (x : X) : MemLp (heatAt b a t x) 2 (conditional U T b a) :=
  (seen_L2 hd ha g ht (false,x)).add (seen_L2 hd ha g ht (true,x))

theorem seen_avg (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (i : Port X) {v ε : ℝ}
    (l : |mean (conditional U T b a) (arrive b a (t-eps)) i - v| ≤ ε)
    (r : |mean (conditional U T b a) (arrive b a (t+eps)) i - v| ≤ ε) :
    |avg (conditional U T b a) (seen b a t i) - v| ≤ ε := by
  have := conditional_prob hd ha g
  obtain ⟨p,hp,e⟩ := seen_mix hd ha t i
  rw [funext e,avg_add ((cut_L2 hd ha g ht.left i).const_mul _) ((cut_L2 hd ha g ht.right i).const_mul _),
    avg_scale,avg_scale]
  unfold mean at l r
  have w := add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp l).1 (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (abs_le.mp r).1 hp.1)
  have y := add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp l).2 (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (abs_le.mp r).2 hp.1)
  rw [abs_le];constructor <;> linarith

theorem cut_point_L2 (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : CutTime t)
    (c : Coeff X) : MemLp (fun z => point c (arrive b a t z)) 2 (conditional U T b a) :=
  memLp_finsetSum univ fun i _ => (cut_L2 hd ha g ht i).const_mul (c i)

theorem seen_var (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (c : Coeff X) :
    var (conditional U T b a) (fun z => ∑ i, c i * seen b a t i z) ≤ 2*budget m U * size c := by
  have := conditional_prob hd ha g
  choose p hp e using seen_mix hd ha t
  let f (i) := c i * (1-p i)
  let k (i) := c i * p i
  have eq (z) : ∑ i, c i * seen b a t i z =
      point f (arrive b a (t-eps) z) + point k (arrive b a (t+eps) z) := by
    unfold point dot
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [e]; unfold f k value; ring
  have l : size f + size k ≤ size c := by
    unfold size
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [f,k,mul_pow,← mul_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [(hp i).1,(hp i).2])
  simp only [eq]
  refine (var_add_le (cut_point_L2 hd ha g ht.left f) (cut_point_L2 hd ha g ht.right k)).trans ?_
  linarith [cut_var hd ha g ht.left f,cut_var hd ha g ht.right k,
    mul_le_mul_of_nonneg_left l (budget_nonneg g)]

theorem heat_var (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (c : X → ℝ) :
    var (conditional U T b a) (fun z => ∑ x, c x * heatAt b a t x z) ≤
      4*budget m U * ∑ x, c x^2 := by
  have h := seen_var hd ha g ht (fun i => c i.2)
  unfold size at h
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at h
  have eq (z) : ∑ x, c x * heatAt b a t x z =
      (∑ x, c x * seen b a t (true,x) z) + ∑ x, c x * seen b a t (false,x) z := by
    simp only [heatAt,cell,seen,mul_add,sum_add_distrib,add_comm]
  simp only [eq]
  exact h.trans_eq (by ring)

end PureHeat.Lattice
