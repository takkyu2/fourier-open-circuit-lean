module

public import Heat.StaticOrthogonal

/-! Every non-energy class can be approximated by static representatives alone. -/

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

theorem charge_decomposition (hd : dimensions d) (ht : 0 < T) (p : Bounded T X)
    (w : Near T X (testSpan T 𝒜 : Set (Family d))) :
    Fixed T X ↔ ∃! c : ℝ,
      Near T (X-c • mass T d) (stationarySpan T 𝒜 : Set (Family d)) := by
  rw [closure_fixed hd ht p w]
  constructor
  · intro z
    obtain ⟨c,h,a⟩ := one_coefficient ht p.sq z
    refine ⟨c,a,?_⟩
    intro b k
    have m := tendsto_nhds_unique (pair_from_residual ht p.sq k) h
    exact mul_right_cancel₀ (by positivity : 2*T^2 ≠ 0) m
  · rintro ⟨c,h,_⟩
    exact restore_mass c h

theorem charge_stationary (hd : dimensions d) (ht : 0 < T) (p : Bounded T X)
    (w : Near T X (testSpan T 𝒜 : Set (Family d))) (e : Fixed T X)
    (k : Tendsto (heatPair T X) (volumes d) (𝓝 0)) :
    Near T X (stationarySpan T 𝒜 : Set (Family d)) := by
  obtain ⟨c,a,b⟩ := one_coefficient ht p.sq ((closure_fixed hd ht p w).mp e)
  have z := tendsto_nhds_unique a k
  have u := (mul_eq_zero.mp z).resolve_right (by positivity : 2*T^2 ≠ 0)
  rwa [u,zero_smul,sub_zero] at b

end PureHeat.Charges
