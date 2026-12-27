module

public import Heat.OneCoefficient

/-! Orthogonality of the entire closed static sector and the coefficient readout. -/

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

theorem stationary_orth (ht : 0 < T) (f : InL2 T X)
    (w : Near T X (stationarySpan T 𝒜 : Set (Family d))) :
    Tendsto (heatPair T X) (volumes d) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε k
  obtain ⟨Y,p,r⟩ := w (ε^2/2/(2*T^2)) (by positivity)
  have g := heatPair_error ht f (c:=0) (δ:=ε^2/2/(2*T^2)) p (by simpa using r)
  filter_upwards [g] with l v
  rw [zero_mul,sub_zero,div_mul_cancel₀ _ (by positivity)] at v
  rw [Real.dist_eq,sub_zero]
  exact (sq_lt_sq.mp (v.trans_lt (half_lt_self (by positivity)))).trans_eq (abs_of_pos k)

theorem restore_mass (c : ℝ)
    (w : Near T (X-c • mass T d) (stationarySpan T 𝒜 : Set (Family d))) :
    Near T X (physicalSpan T 𝒜 : Set (Family d)) := by
  intro δ p
  obtain ⟨Y,k,r⟩ := w δ p
  refine ⟨Y + c • mass T d, Submodule.add_mem _ (static_sub T 𝒜 k)
    (Submodule.smul_mem _ c (mass_mem T 𝒜)),?_⟩
  filter_upwards [r] with l v
  have e (x) : X l x - (Y + c • mass T d) l x = (X - c • mass T d) l x - Y l x := by
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul];ring
  simp_rw [e]
  exact v

theorem pair_from_residual (ht : 0 < T) (f : InL2 T X) {c : ℝ}
    (w : Near T (X-c • mass T d) (stationarySpan T 𝒜 : Set (Family d))) :
    Tendsto (heatPair T X) (volumes d) (𝓝 (c*(2*T^2))) := by
  have g := (mass_bounded ht d).sq
  have q := (stationary_orth ht (f.minus (g.mul c)) w).add_const (c*(2*T^2))
  rw [zero_add] at q
  refine q.congr' ?_
  filter_upwards [g,f] with l v y
  change (cov (equilibrium T l) (fun z => X l z-c*mass T d l z) (mass T d l)) / volumeOf l +
    c*(2*T^2) = heatPair T X l
  have b : cov (equilibrium T l) (fun z => c*mass T d l z) (mass T d l) =
      c * cov (equilibrium T l) (mass T d l) (mass T d l) := by
    simp only [cov,mul_assoc,integral_const_mul]
  rw [cov_sub_left y.lp (v.scale c).lp v.lp,b,cov_self,sub_div,mul_div_assoc,
    ← mass_ms ht l]
  unfold sqV heatPair innerV;ring

end PureHeat.Charges
