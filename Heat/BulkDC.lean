module

public import Heat.Entries

/-! The volume-first open response, its DC tensor and the vanishing Drude weight. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Process Band
variable {d : ℕ} {T t s : ℝ}

instance countable_volumes (d : ℕ) : (volumes d).IsCountablyGenerated := by
  unfold volumes
  infer_instance

theorem C_even (hd : dimensions d) (ht : 0 < T) (l : Size d) (h : Fin d → ℝ) (t : ℝ) :
    C l T h t = C l T h (-t) := by
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have k := (steady hd a.2 ht h).1 t 0
  rw [zero_sub,← cov_symm] at k
  exact congrArg (· / density (SitesOf l) T) k

theorem volume_at (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (t : ℝ) :
    Tendsto (fun l : Size d => C l T h t) (volumes d) (𝓝 (bulkC T h t)) := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> omega⟩
  have v (u : ℝ) (p : 0 ≤ u) : ∃ y,
      Tendsto (fun l : Size d => C l T h u) (volumes d) (𝓝 y) :=
    Reply.entry_limit hd ht h h p
  have y : ∃ y, Tendsto (fun l : Size d => C l T h t) (volumes d) (𝓝 y) := by
    rcases le_total 0 t with p|p
    · exact v _ p
    · obtain ⟨z,hz⟩ := v _ (neg_nonneg.mpr p)
      exact ⟨z,hz.congr' (Eventually.of_forall fun l => (C_even hd ht l h t).symm)⟩
  obtain ⟨z,p⟩ := y
  rw [bulkC,p.limUnder_eq]
  exact p

theorem volume_open (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (hs : 0 < s) :
    Tendsto (fun l : Size d => response l T h s) (volumes d) (𝓝 (lap s (bulkC T h))) := by
  rw [tendsto_iff_seq_tendsto]
  intro L hL
  have k : cluster (fun n => C (L n) T h) (bulkC T h) id :=
    ⟨strictMono_id,fun t => (volume_at hd ht h t).comp hL⟩
  exact volume_transform (fun n => geometry (L n)) (fun n => angles (L n)) hd ht h k hs

theorem bulk_rate (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) (hs : 0 < s) (hk : s ≤ 1) :
    |lap s (bulkC T h) - normSq h / 2| ≤ 35 * Real.sqrt s * normSq h / 2 :=
  le_of_tendsto (((volume_open hd ht h hs).sub_const _).abs)
    (Eventually.of_forall fun l => finite_response_rate hd ht l h hs hk)

theorem open_fourier (hd : dimensions d) (ht : 0 < T) (h : Fin d → ℝ) :
    DC h (fun s => lap s (bulkC T h)) :=
  dc_of_rate h (fun _ => bulk_rate hd ht h)

end PureHeat.Lattice
