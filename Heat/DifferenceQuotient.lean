module

public import Heat.PortNorm

/-! A norm-controlled difference quotient for the physical centered momentum. -/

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

def lin (T x : ℝ) := x - T
def diffq (T u x : ℝ) := (betaLap T u)⁻¹ * deltaLap T u x

theorem lin_mean (ht : 0 < T) : ZeroMean T (lin T) := by
  have := prob ht
  have k : MemLp (fun x => x) 2 (Gate.law T) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (law_int ht 2)
  refine ⟨measurable_id.sub measurable_const,k.sub (memLp_const T),?_⟩
  unfold lin
  rw [integral_sub (k.integrable (by norm_num)) (integrable_const T),law_one ht]
  simp

theorem diffq_mean (ht : 0 < T) (hu : 0 < u) : ZeroMean T (diffq T u) :=
  ((lap_center ht hu.le).zeroMean ht).scale _

theorem diffq_eq (ht : 0 < T) (hu : 0 < u) (x : ℝ) :
    diffq T u x = (1+u*T)^2 * slope0 x u - T*(1+u*T) := by
  unfold diffq betaLap deltaLap meanLap slope0 ramp wave
  rw [mul_comm x u]
  field_simp
  ring

theorem diffq_limit (ht : 0 < T) (x : ℝ) :
    Tendsto (fun u => diffq T u x) (𝓝[>] 0) (𝓝 (lin T x)) := by
  have e : Tendsto (fun u => 1+u*T) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have k : Tendsto (fun u => u) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (k.mul_const T).const_add 1
  have k := ((e.pow 2).mul (slope0_limit x)).sub (e.const_mul T)
  rw [one_pow,one_mul,mul_one] at k
  exact k.congr' ((eventually_mem_nhdsWithin).mono fun u hu => (diffq_eq ht hu x).symm)

def boundQ (T x : ℝ) := (1+T)^2*x + T*(1+T) + (x+T)
theorem diffq_bound (ht : 0 < T) (hu : 0 < u) (ku : u ≤ 1) {x : ℝ} (hx : 0 < x) :
    |diffq T u x - lin T x| ≤ boundQ T x := by
  have k := slope0_range hx.le hu
  have p : 1+u*T ≤ 1+T := by nlinarith
  rw [diffq_eq ht hu,lin,boundQ]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ((abs_sub _ _).trans ?_))
  · have z := k.1
    rw [abs_of_nonneg (by positivity : 0 ≤ (1+u*T)^2*slope0 x u),
        abs_of_nonneg (by positivity : 0 ≤ T*(1+u*T))]
    gcongr
    exact k.2
  · rw [abs_of_pos hx,abs_of_pos ht]


theorem diffq_ms (ht : 0 < T) :
    Tendsto (fun u => ms (Gate.law T) (fun x => diffq T u x - lin T x)) (𝓝[>] 0) (𝓝 0) := by
  have := prob ht
  have k : MemLp (fun x => x) 2 (Gate.law T) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (law_int ht 2)
  have e : MemLp (boundQ T) 2 (Gate.law T) :=
    ((k.const_mul ((1+T)^2)).add (memLp_const (T*(1+T)))).add (k.add (memLp_const T))
  have h : Tendsto (fun u => ms (Gate.law T) (fun x => diffq T u x - lin T x))
      (𝓝[>] 0) (𝓝 (∫ _x, (0:ℝ) ∂Gate.law T)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (boundQ T x)^2)
      ?_ ?_ e.integrable_sq (ae_of_all _ fun x => ?_)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (((diffq_mean ht hu).meas.sub (lin_mean ht).meas).pow_const 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
        with u hu p
      filter_upwards [ae_positive T] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((diffq_bound ht hu (le_of_lt p) hx).trans (le_abs_self _))
    · simpa only [sub_self,zero_pow (by norm_num : 2 ≠ 0)] using
        ((diffq_limit ht x).sub_const (lin T x)).pow 2
  simpa only [integral_zero] using h

end PureHeat.Charges
