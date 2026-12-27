module

public import Heat.TimedPlace

/-! A common continuous clock makes every fixed finite list of update decisions locally constant almost surely. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

open Charges (Lift Wire Gas Edge uniformTime)
open Band Gate
variable {o : Place d} {e : Edge d}

def Settles {A : Type} (x : Relative d) (f : Place d → A) :=
  ∃ a, ∀ᶠ o in approach x, f o = a

def Converges (x : Relative d) (f : Place d → ℝ) :=
  ∃ a, Tendsto f (approach x) (𝓝 a)

theorem stamp_limit (x : Relative d) (r : ℝ) (e : Edge d) :
    Tendsto (fun o => stamp (field o) r e) (approach x) (𝓝 (stamp x r e)) := by
  have k : Continuous (fun z : Relative d => stamp z r e) := by
    exact (((continuous_apply e.1).comp continuous_subtype_val).add continuous_const).add
      continuous_const
  exact (k.tendsto _).comp (near_x x)

theorem time_generic (x : Relative d) (t : ℝ) (e : Edge d) :
    ∀ᵐ r ∂uniformTime, ∀ m : ℤ, t - stamp x r e ≠ m := by
  rw [ae_all_iff]
  intro m
  have p : ∀ᵐ r ∂uniformTime, r ≠ t - phase d x.1 e - (m:ℝ) := by
    rw [ae_iff];simp [uniformTime]
  filter_upwards [p] with r h k
  exact h (by unfold stamp at k;linarith)

theorem eventually_part (x : Relative d) (t : ℝ) (e : Edge d) :
    ∀ᵐ r ∂uniformTime, ∀ᶠ o in approach x,
      ⌊t - stamp (field o) r e⌋ = ⌊t - stamp x r e⌋ := by
  filter_upwards [time_generic x t e] with r h
  let y := t - stamp x r e
  have q : (⌊y⌋ : ℝ) < y := (Int.floor_le y).lt_of_ne (Ne.symm (h _))
  have k := (stamp_limit x r e).const_sub t
  filter_upwards [k.eventually (lt_mem_nhds q),k.eventually (gt_mem_nhds (Int.lt_floor_add_one y))]
    with w a b
  exact Int.floor_eq_iff.mpr ⟨le_of_lt a,b⟩

theorem returns_fix (x : Relative d) (t u : ℝ) (e : Edge d) :
    ∀ᵐ r ∂uniformTime, ∀ᶠ o in approach x,
      returns (stamp (field o) r) e t u = returns (stamp x r) e t u := by
  filter_upwards [eventually_part x t e,eventually_part x u e] with r p q
  filter_upwards [p,q] with w m n
  rw [returns,m,n,returns]

theorem eventually_action (x : Relative d) (t u : ℝ) :
    ∀ᵐ r ∂uniformTime, ∀ e : Edge d, Settles x
      (fun o => link o e ∈ active (zone o r) t u) := by
  rw [ae_all_iff]
  intro e
  filter_upwards [returns_fix x t u e] with r p
  refine ⟨(returns (stamp x r) e t u).Nonempty,?_⟩
  filter_upwards [p] with w h
  rw [in_time,← h]
  exact propext (exists_congr fun m => (mem_returns m).symm)

theorem phase_tone (o : Place d) (r t : ℝ) (e : Edge d) (f : ℝ → ℝ) :
    tone (zone o r) f t (link o e) = tone (stamp (field o) r) f t e := by
  rw [zone,dial,Charges.tone_rebase,tone,tone]
  apply sum_congr
  · ext n
    rw [mem_returns,mem_returns,stamp_eq,Set.mem_Ioc,Set.mem_Ioc]
    constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  intro n _
  rw [stamp_eq]
  congr 1; ring

theorem tone_converges (x : Relative d) (t : ℝ) (e : Edge d)
    {f : ℝ → ℝ} (h : Continuous f) :
    ∀ᵐ r ∂uniformTime, Converges x (fun o => tone (zone o r) f t (link o e)) := by
  filter_upwards [returns_fix x (t-eps) (t+eps) e] with r q
  refine ⟨tone (stamp x r) f t e,?_⟩
  simp_rw [phase_tone,tone]
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ (fun n _ =>
    (h.tendsto _).comp (((stamp_limit x r e).add_const (n:ℝ)).const_sub t)))
  filter_upwards [q] with o g
  rw [g];rfl

end PureHeat.Spatial
