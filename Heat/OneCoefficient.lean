module

public import Heat.ReadCoefficient

/-! An actual scalar complement after closure of the static modes. -/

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

theorem one_coefficient (ht : 0 < T) (f : InL2 T X)
    (w : Near T X (physicalSpan T 𝒜 : Set (Family d))) :
    ∃ c : ℝ, Tendsto (heatPair T X) (volumes d) (𝓝 (c*(2*T^2))) ∧
      Near T (X-c • mass T d) (stationarySpan T 𝒜 : Set (Family d)) := by
  obtain ⟨a,m⟩ := heatPair_limit ht f w
  let c := a/(2*T^2)
  have e : c*(2*T^2) = a := div_mul_cancel₀ _ (by positivity)
  rw [← e] at m
  refine ⟨c,m,?_⟩
  intro δ k
  obtain ⟨Y,y,g⟩ := w (δ/4) (by positivity)
  obtain ⟨U,u,r,rfl⟩ := physical_unpack y
  have z := le_of_tendsto ((m.sub_const (r*(2*T^2))).pow 2) (heatPair_error ht f u g)
  have v : (r-c)^2 * (2*T^2) ≤ δ/4 := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2*T^2)).mp
    nlinarith only [z]
  refine ⟨U,u,?_⟩
  filter_upwards [g,f,(stationary_of_mem ht u).2.sq,(mass_bounded ht d).sq] with l b x t h
  have q : sqV T (fun a => (U+r • mass T d) l a - (U+c • mass T d) l a) ≤ δ/4 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_left_eq_sub,← sub_mul]
    rw [sqV_mul,mass_ms ht]
    exact v

  have d₁ : (fun a => (X-c • mass T d) l a - U l a) =
      (fun a => X l a-(U+c • mass T d) l a) := by
    funext a
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [d₁]
  refine (square_triangle x (t.plus (h.scale r)) (t.plus (h.scale c))).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add b q) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end PureHeat.Charges
