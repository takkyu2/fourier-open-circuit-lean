module

public import Heat.OpenMinimum

/-! Observation at a moving root in growing tori. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

structure Place (d : ℕ) where
  size : Size d
  site : SitesOf size
  clock : Charges.Lift size

def siteMap (o : Place d) := recenter o.size o.site

def field (o : Place d) : Relative d :=
  relative (o.clock.1 ∘ siteMap o) ((cover_shift o.size o.site).short o.clock.2)

@[simp] theorem home (o : Place d) : siteMap o 0 = o.site := by
  ext j; simp [siteMap,recenter,reduce]

theorem field_at (o : Place d) (v : Sites d) :
    (field o).1 v = o.clock.1 (siteMap o v) - o.clock.1 o.site := by
  simp [field,relative,centered]

def approach (x : Relative d) : Filter (Place d) :=
  (volumes d).comap Place.size ⊓ (𝓝 x).comap field

instance (x : Relative d) : (approach x).IsCountablyGenerated := by
  unfold approach
  infer_instance

theorem grows (x : Relative d) : Tendsto Place.size (approach x) (volumes d) :=
  tendsto_comap.mono_left inf_le_left

theorem near_x (x : Relative d) : Tendsto field (approach x) (𝓝 x) :=
  tendsto_comap.mono_left inf_le_right

theorem near_site (x : Relative d) (v : Sites d) :
    Tendsto (fun o => o.clock.1 (siteMap o v) - o.clock.1 o.site) (approach x) (𝓝 (x.1 v)) := by
  have u : Continuous (fun x : Relative d => x.1 v) :=
    (continuous_apply _).comp continuous_subtype_val
  simpa only [Function.comp_def,field_at] using (u.tendsto x).comp (near_x x)

def HasBoundary (F : Place d → ℝ) := ∀ x : Relative d, ∃ c, Tendsto F (approach x) (𝓝 c)

theorem neighborhoods {F : Place d → ℝ} (p : HasBoundary F) (hη : 0 < η) (x : Relative d) :
    ∃ (u : Set (Relative d)) (c : ℝ), IsOpen u ∧ x ∈ u ∧
      ∀ᶠ l in volumes d, ∀ i : SitesOf l, ∀ a : Charges.Lift l,
        field ⟨l,i,a⟩ ∈ u → |F ⟨l,i,a⟩ - c| < η := by
  obtain ⟨c,k⟩ := p x
  obtain ⟨_,m,_,n,w⟩ := eventually_inf.mp (Metric.tendsto_nhds.mp k η hη)
  obtain ⟨B,hB,z⟩ := mem_comap.mp m
  obtain ⟨U,hU,y⟩ := mem_comap.mp n
  obtain ⟨u,j,g,r⟩ := mem_nhds_iff.mp hU
  refine ⟨u,c,g,r,?_⟩
  filter_upwards [hB] with l h i a q
  rw [← Real.dist_eq]
  exact w ⟨l,i,a⟩ ⟨z h,y (j q)⟩


theorem interpolate_field {F : Place d → ℝ} (p : HasBoundary F) (hη : 0 < η) :
    ∃ G : C(Relative d, ℝ), ∀ᶠ l in volumes d,
      ∀ i : SitesOf l, ∀ a : Charges.Lift l, |F ⟨l,i,a⟩ - G (field ⟨l,i,a⟩)| ≤ η := by
  choose U c hu hx h using neighborhoods p hη
  obtain ⟨J,k⟩ := isCompact_univ.elim_finite_subcover U hu
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have cover : Set.univ ⊆ ⋃ i : ↥J, U i := by
    intro x m
    obtain ⟨i,hi,v⟩ := Set.mem_iUnion₂.mp (k m)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,v⟩
  obtain ⟨ρ,b⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ _
    (fun i : ↥J => hu i) cover
  refine ⟨⟨fun y => ∑ i, ρ i y*c i,by fun_prop⟩,?_⟩
  filter_upwards [(J.eventually_all.mpr (fun i _ => h i))] with l hl i a
  let o : Place d := ⟨l,i,a⟩
  let y := field o
  have s : ∑ i, ρ i y = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ y)
  have step (j : ↥J) : |ρ j y * (F o-c j)| ≤ ρ j y * η := by
    by_cases m : ρ j y = 0
    · simp [m]
    have u : y ∈ U j := b j (subset_tsupport _ (show y ∈ Function.support (ρ j) from m))
    rw [abs_mul,abs_of_nonneg (ρ.nonneg j y)]
    exact mul_le_mul_of_nonneg_left (hl j j.2 i a u).le (ρ.nonneg j y)
  change |F o - ∑ j, ρ j y*c j| ≤ η
  have e : F o - ∑ j, ρ j y*c j = ∑ j, ρ j y*(F o-c j) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,s,one_mul]
  rw [e]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => step j)).trans_eq
    (by rw [← sum_mul,s,one_mul]))

end PureHeat.Spatial
