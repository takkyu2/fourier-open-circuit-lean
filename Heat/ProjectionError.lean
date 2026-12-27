module

public import Heat.PhysicalSpan

/-! The strong closure of the actual static and energy span equals the fixed subspace. -/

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

variable {𝒜 : Set (Family d)}

theorem projection_error (x : Square T F) (y : Square T G) (z : Square T H) :
    sqV T (fun a => F a-H a) ≤ sqV T (fun a => F a-G a) +
      2*((innerV T F G-innerV T F H) - (innerV T H G-innerV T H H)) := by
  have e := sqV_pos T (fun a => G a-H a)
  have m (F G : Box l → ℝ) (a : Square T F) (b : Square T G) :
      sqV T (fun x => F x-G x) = sqV T F + sqV T G - 2*innerV T F G := by
    rw [sqV,sqV,sqV,innerV,ms_sub a.lp b.lp]; ring
  have p : innerV T H H = sqV T H := by rw [innerV,cov_self,sqV]
  have k : innerV T H G = innerV T G H := by
    unfold innerV cov
    simp_rw [mul_comm (H _) (G _)]
  rw [m _ _ y z] at e
  rw [m _ _ x z,m _ _ x y,p,k]
  linarith

theorem Invariant.project (h : Invariant T X)
    (w : Near T X (testSpan T 𝒜 : Set (Family d))) :
    Near T X (physicalSpan T 𝒜 : Set (Family d)) := by
  intro δ k
  obtain ⟨Y,y,q⟩ := w (δ/2) (by positivity)
  obtain ⟨a,V,m,v,b⟩ := span_rep h.dim h.temp y
  have s := b X h
  have t := b V (physical_invariant h.dim h.temp m).1
  unfold Same at s t
  have r := s.sub t
  rw [sub_zero] at r
  refine ⟨V,m,?_⟩
  filter_upwards [q,h.square,a.1,v.sq,r.eventually (gt_mem_nhds (by positivity : 0 < δ/4))]
    with l e x f g i
  exact (projection_error x f g).trans (by linarith)

theorem closure_fixed (hd : dimensions d) (ht : 0 < T) (p : Bounded T X)
    (w : Near T X (testSpan T 𝒜 : Set (Family d))) :
    Fixed T X ↔ Near T X (physicalSpan T 𝒜 : Set (Family d)) := by
  constructor
  · intro k
    have h : Invariant T X := ⟨hd,ht,p.sq,p.bound,k,
      near_regular w (fun _ y => (span_rep hd ht y).1)⟩
    exact h.project w
  · exact fun k => fixed_of_near hd ht p.sq k (fun _ m =>
      ⟨(physical_invariant hd ht m).1.square,(physical_invariant hd ht m).2⟩)

end PureHeat.Charges
