module

public import Heat.ChargeDecomposition

/-! Calculus of approximation with the per-volume second moment. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {S : Submodule ℝ (Family d)}

def Approximates (T : ℝ) (S : Submodule ℝ (Family d)) (X : Family d) :=
  InL2 T X ∧ Near T X (S : Set (Family d))

theorem approximates_of_mem (p : X ∈ S) (k : InL2 T X) : Approximates T S X := by
  refine ⟨k,fun δ h => ⟨X,p,Eventually.of_forall fun l => ?_⟩⟩
  simpa [sqV,ms] using h.le

theorem Approximates.plus (k : ∀ Y ∈ S, InL2 T Y)
    (p : Approximates T S X) (q : Approximates T S Y) : Approximates T S (X+Y) := by
  refine ⟨p.1.plus q.1,fun δ h => ?_⟩
  obtain ⟨A,a,g⟩ := p.2 (δ/4) (by positivity)
  obtain ⟨B,b,f⟩ := q.2 (δ/4) (by positivity)
  refine ⟨A+B,Submodule.add_mem _ a b,?_⟩
  filter_upwards [g,f,p.1,q.1,k _ a,k _ b] with l r t i j u v
  have s := square_triangle (i.plus j) (u.plus j) (u.plus v)
  simp only [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub] at s
  exact s.trans (by linarith)

theorem Approximates.scale (p : Approximates T S X) (c : ℝ) :
    Approximates T S (c • X) := by
  refine ⟨p.1.mul c,fun δ h => ?_⟩
  obtain ⟨A,a,g⟩ := p.2 (δ/(1+c^2)) (by positivity)
  refine ⟨c • A,Submodule.smul_mem _ _ a,?_⟩
  filter_upwards [g] with l r
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,sqV_mul]
  have k := (le_div_iff₀ (by positivity : 0 < 1+c^2)).mp r
  linarith [sqV_pos T (fun x => X l x-A l x)]

theorem Near.through {A : Set (Family d)}
    (w : Near T X A) (p : InL2 T X) (r : ∀ Y ∈ A, Approximates T S Y)
    (k : ∀ Y ∈ S, InL2 T Y) : Near T X (S : Set _) := by
  intro δ h
  obtain ⟨Y,m,a⟩ := w (δ/4) (by positivity)
  obtain ⟨Z,n,b⟩ := (r Y m).2 (δ/4) (by positivity)
  refine ⟨Z,n,?_⟩
  filter_upwards [a,b,p,(r Y m).1,k _ n] with l e f x y z
  exact (square_triangle x y z).trans (by linarith)

end PureHeat.Charges
