module

public import Heat.ProjectionError

/-! The coefficient of the energy mode converges in the full rectangular limit. -/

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

theorem heatPair_eq (ht : 0 < T) (y : Environmental Y)
    (p : Square T (Y l)) (q : Square T (mass T d l)) (k : ℝ) :
    heatPair T (Y+k • mass T d) l = k*(2*T^2) := by
  have e : cov (equilibrium T l) (fun x => k * mass T d l x) (mass T d l) =
      k * cov (equilibrium T l) (mass T d l) (mass T d l) := by
    simp only [cov,mul_assoc,integral_const_mul]
  change cov (equilibrium T l) (fun x => Y l x + k * mass T d l x) (mass T d l) / volumeOf l = _
  rw [cov_add_left p.lp (q.scale k).lp q.lp,e,add_div,mul_div_assoc,cov_self]
  change innerV T (Y l) (mass T d l) + k * sqV T (mass T d l) = _
  rw [mass_static ht y p,mass_ms ht,zero_add]

theorem heatPair_error (ht : 0 < T) (f : InL2 T X) {c : ℝ}
    (p : Y ∈ stationarySpan T 𝒜)
    (k : ∀ᶠ l in volumes d, sqV T (fun x => X l x-(Y+c • mass T d) l x) ≤ δ) :
    ∀ᶠ l in volumes d, (heatPair T X l-c*(2*T^2))^2 ≤ δ*(2*T^2) := by
  obtain ⟨e,b⟩ := stationary_of_mem ht p
  filter_upwards [k,f,b.sq,(mass_bounded ht d).sq] with l r x y h
  have z := (innerV_dist x (y.plus (h.scale c)) h).trans
    (mul_le_mul_of_nonneg_right r (sqV_pos _ _))
  rw [← heatPair_eq ht e.1 y h c]
  rw [mass_ms ht] at z
  exact z

theorem heatPair_limit (ht : 0 < T) (f : InL2 T X)
    (w : Near T X (physicalSpan T 𝒜 : Set (Family d))) :
    ∃ a, Tendsto (heatPair T X) (volumes d) (𝓝 a) := by
  apply PL.Probe.continuous_limit
  intro ε k
  obtain ⟨Y,y,g⟩ := w (ε^2/2/(2*T^2)) (by positivity)
  obtain ⟨Z,b,c,rfl⟩ := physical_unpack y
  refine ⟨fun _ => c*(2*T^2),⟨_,tendsto_const_nhds⟩,?_⟩
  filter_upwards [heatPair_error ht f b g] with l r
  rw [div_mul_cancel₀ _ (by positivity)] at r
  exact (sq_lt_sq.mp (r.trans_lt (half_lt_self (by positivity)))).trans_eq (abs_of_pos k)

end PureHeat.Charges
