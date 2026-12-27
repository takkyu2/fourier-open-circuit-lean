module

public import Heat.Source

/-! Static normalization and the real-space thermodynamic structure factor. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response

open Stats Circuit Band Gibbs PureHeat.Lattice Classical
variable {d : ℕ} {l : Size d} {T τ K R B ε : ℝ} {ψ : Temperature d}
    {a : SitesOf l → ℝ} {x : Sites d}

def against (l : Size d) (T R t : ℝ) (ψ : Temperature d) :=
  ∑ i, profile l ψ R i * susceptibility l T t i

def spinSum (l : Size d) (T R t : ℝ) (ψ : Temperature d) (s : Bool)
    (a : Heights (geometry l)) :=
  pairing (data l ψ R) (response T (geometry l) a.1 t (s,0))

theorem spin_int (hd : dimensions d) (hT : 0 < T) (l : Size d) (R t : ℝ)
    (ψ : Temperature d) (s : Bool) :
    Integrable (spinSum l T R t ψ s) (angles l) ∧
    (∫ a, spinSum l T R t ψ s a ∂angles l) = ∑ i, data l ψ R i *
      cov (productLaw T (geometry l) (angles l))
        (P T (geometry l) (s,0)) (U (geometry l) t i) := by
  have k (i : Port (SitesOf l)) (_ : i ∈ univ) :
      Integrable (fun a : Heights (geometry l) =>
        data l ψ R i * response T (geometry l) a.1 t (s,0) i) (angles l) :=
    (crossed hd _ hT (angles l) t (s,0) i).1.const_mul _
  refine ⟨integrable_finsetSum _ k,?_⟩
  unfold spinSum pairing
  rw [integral_finsetSum _ k]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,(crossed hd _ hT _ _ _ _).2]

theorem spin_eq (hd : dimensions d) (hT : 0 < T) (l : Size d) (R t : ℝ) (ψ : Temperature d) :
    against l T R t ψ = ∑ s, ∫ a, spinSum l T R t ψ s a ∂angles l := by
  unfold against susceptibility
  simp only [side_cc hd _ hT,(spin_int hd hT l R t ψ _).2,Fintype.sum_prod_type,
    data,Fintype.sum_bool,mul_add,sum_add_distrib]

theorem close_avg {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} {y ε : ℝ} (k : Integrable f μ)
    (b : ∀ a, |f a - y| ≤ ε) : |(∫ a, f a ∂μ) - y| ≤ ε := by
  have r := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun a => f a - y)
    (C:=ε) (ae_of_all _ fun a => by rw [Real.norm_eq_abs];exact b a)
  simpa [integral_sub k (integrable_const y)] using r

theorem susceptibility_limit [NeZero d] (hd : dimensions d) (hT : 0 < T) (ht : 0 ≤ τ)
    (hk : 0 ≤ K) (hp : SlopeBound ψ K) (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ l in volumes d,
      |against l T R (R^2*τ) ψ - 2 * theta ψ 0 τ| ≤ ε := by
  filter_upwards [tagged hd hT ht hk hp (half_pos he)] with R h
  filter_upwards [h] with l k
  have f (s : Bool) := close_avg (y:=theta ψ 0 τ)
    (spin_int hd hT l R (R^2*τ) ψ s).1 (fun a => k a.2 s)
  rw [spin_eq hd hT,Fintype.sum_bool,two_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (f true) (f false)).trans_eq (add_halves _))

end PureHeat.Response
