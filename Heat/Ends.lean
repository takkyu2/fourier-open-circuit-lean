module

public import Heat.Pending
public import Heat.Embed

/-! Uniform mean errors for both ends of the measured physical transfer. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R : ℝ}
  {z : PhaseSpace X d} {i : Port X}

variable {e : Links X d}

variable [Fintype X] {U m : ℝ} {T : X → ℝ}

theorem cut_mean (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : CutTime t)
    (i : Port X) : |mean (conditional U T b a) (arrive b a t) i| ≤ cap m U := by
  rcases ht with rfl|ht
  · rw [entrance hd ha]
    have := conditional_prob hd ha g
    have h : MemLp (value i) 2 (conditional U T b a) := pre_L2 (original hd ha) g i
    exact (avg_ms h).trans (Real.sqrt_le_sqrt (pre_second (original hd ha) g i))
  · exact (from_start hd ha g ht).bounded _

theorem seen_bound (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (i : Port X) : |avg (conditional U T b a) (seen b a t i)| ≤ cap m U := by
  simpa only [sub_zero] using seen_avg hd ha g ht i (v:=0)
    (by simpa using cut_mean hd ha g ht.left i)
    (by simpa using cut_mean hd ha g ht.right i)

theorem pending_L2 (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (e : Links X d) : MemLp (pending b a t e) 2 (conditional U T b a) := by
  have := conditional_prob hd ha g
  by_cases he : e ∈ inside a d t
  · rw [funext (pending_port hd ha he)]
    exact (seen_L2 hd ha g ht _).sub (cut_L2 hd ha g ht.right _)
  · rw [funext (pending_off hd ha he)]
    exact memLp_const _

theorem pending_mean (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (e : Links X d) : |avg (conditional U T b a) (pending b a t e)| ≤ 2*cap m U := by
  have := conditional_prob hd ha g
  by_cases he : e ∈ inside a d t
  · rw [funext (pending_port hd ha he),
      avg_sub (seen_L2 hd ha g ht _) (cut_L2 hd ha g ht.right _),two_mul]
    exact (abs_sub _ _).trans (add_le_add (seen_bound hd ha g ht _) (cut_mean hd ha g ht.right _))
  · rw [funext (pending_off hd ha he)]
    simp [avg,cap]

theorem whole_L2 (hd : dimensions d) (ha : short b a) (g : Range T m U) (t : ℝ)
    (e : Links X d) : MemLp (whole b a t e) 2 (conditional U T b a) := by
  have := conditional_prob hd ha g
  exact trial_lp (ha.spacing hd) (starting hd ha g).toStage e eps (eps+t)

theorem ReadTime.nonneg (h : ReadTime t) : 0 ≤ t := by
  rcases h with rfl|h <;> linarith [eps_pos]

theorem through_L2 (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (e : Links X d) : MemLp (through b a t e) 2 (conditional U T b a) := by
  rw [funext (through_split hd ha ht.nonneg e)]
  exact ((whole_L2 hd ha g t e).add
    (pending_L2 hd ha g (.inl rfl) e)).sub (pending_L2 hd ha g ht e)

theorem through_error (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : ReadTime t)
    (e : Links X d) :
    |avg (conditional U T b a) (through b a t e) -
      avg (conditional U T b a) (whole b a t e)| ≤ 4*cap m U := by
  have := conditional_prob hd ha g
  have l := whole_L2 hd ha g t e
  have k := pending_L2 hd ha g (t:=0) (.inl rfl) e
  have u := pending_L2 hd ha g ht e
  have p := avg_sub (l.add k) u
  simp only [Pi.add_def,avg_add l k] at p
  rw [funext (through_split hd ha ht.nonneg e),p]
  have q := abs_le.mp (pending_mean hd ha g (t:=0) (.inl rfl) e)
  have r := abs_le.mp (pending_mean hd ha g ht e)
  rw [abs_le];constructor <;> linarith

end PureHeat.Lattice
