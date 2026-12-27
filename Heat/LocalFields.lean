module

public import Heat.CylinderNear
public import Heat.FieldClosure

/-! Local cylinders, the energy and arbitrary admissible environmental densities. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {F G : C(Reading J, ℝ)}

theorem cylinder_bounded (ht : 0 < T) (F : C(Reading J, ℝ)) : Bounded T (cylinder T J F) := by
  have b (x) : |F x| ≤ ‖F‖ := (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm x)
  exact Bounded.of_le (Eventually.of_forall (sq_cylinder ht F))
    (Eventually.of_forall fun l => (centered_cell ht b l).bound ht)

theorem local_basis (ht : 0 < T) (m : X ∈ localSet T 𝒜) :
    Bounded T X ∧ Approximates T (testSpan T 𝒜) X := by
  rcases m with rfl|h|⟨J,F,rfl⟩
  · have k := mass_bounded ht d
    exact ⟨k,approximates_of_mem (Submodule.subset_span (Or.inl rfl)) k.sq⟩
  · have k := h.2.2.2
    exact ⟨k,approximates_of_mem (Submodule.subset_span (Or.inr (Or.inl h))) k.sq⟩
  · exact ⟨cylinder_bounded ht F,(cylinder_bounded ht F).sq,cylinder_near ht _ F⟩

theorem local_linear (hd : dimensions d) (ht : 0 < T) (m : X ∈ localSpan T 𝒜) :
    Bounded T X ∧ Approximates T (testSpan T 𝒜) X := by
  unfold localSpan at m
  induction m using Submodule.span_induction with
  | mem _ h => exact local_basis ht h
  | zero => exact ⟨bounded_zero _ _,approximates_of_mem (Submodule.zero_mem _) (inL2_zero _ _)⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1,a.2.plus (fun _ m => (span_rep hd ht m).1.1) b.2⟩
  | smul c _ _ a => exact ⟨a.1.scale c,a.2.scale c⟩

theorem LocalField.bounded (p : LocalField T 𝒜 X) (hd : dimensions d) (ht : 0 < T) :
    Bounded T X := by
  obtain ⟨Y,m,a⟩ := p.2 1 one_pos
  obtain ⟨u,C,_,b⟩ := (local_linear hd ht m).1
  apply Bounded.of_le (B:=2*(1+C)) p.1
  filter_upwards [a,p.1,u,b,inL2_zero T d] with l k f g r z
  have s := square_triangle f g z
  simp only [Pi.zero_apply,sub_zero] at s
  exact s.trans (by linarith)

theorem LocalField.dense (p : LocalField T 𝒜 X) (hd : dimensions d) (ht : 0 < T) :
    Near T X (testSpan T 𝒜 : Set (Family d)) :=
  p.2.through p.1 (fun _ h => (local_linear hd ht h).2) (fun _ h => (span_rep hd ht h).1.1)

theorem local_charge (hd : dimensions d) (ht : 0 < T) (p : LocalField T 𝒜 X) :
    Fixed T X ↔ ∃! c : ℝ,
      Near T (X-c • mass T d) (stationarySpan T 𝒜 : Set (Family d)) :=
  charge_decomposition hd ht (p.bounded hd ht) (p.dense hd ht)

theorem local_static (hd : dimensions d) (ht : 0 < T) (p : LocalField T 𝒜 X)
    (q : Fixed T X) (k : Tendsto (heatPair T X) (volumes d) (𝓝 0)) :
    Near T X (stationarySpan T 𝒜 : Set (Family d)) :=
  charge_stationary hd ht (p.bounded hd ht) (p.dense hd ht) q k

end PureHeat.Charges
