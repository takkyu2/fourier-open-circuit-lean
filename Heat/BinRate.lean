module

public import Heat.Column

/-! The signed row sum is the difference quotient along a constant-energy line. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Grid Classical
variable {p : Pair} {z : State} {c : Code} {r k : ℕ} {ψ : Code → ℝ} {v : ℝ}

variable {f g : Pair → ℝ} {L : State → ℝ} {B C M : ℝ}

open Real
variable {s t x y h : ℝ}

theorem retain_row (hp : fuel p) (hv : v ∈ unit) (r : ℕ) (s t : ℝ) :
    (∫ u, score r (retain s t) (p,u,v) ∂coin) =
      carry s t (address p r (firstBin p r)) := by
  rw [score_avg hp hv (k:=firstBin p r) ?_,ite_eq_left (bin_j p r)]
  · exact ite_eq_left rfl
  · intro c q e ne
    exact ite_eq_right (show c.k ≠ c.j by rw [index_j q e]; exact ne)

theorem relay_row (hp : fuel p) (hv : v ∈ unit) (r : ℕ) (s t : ℝ) :
    (∫ u, score r (relay s t) (p,u,v) ∂coin) =
      carry s t (address p r (firstBin p r+1)) := by
  rw [score_avg hp hv (k:=firstBin p r+1) ?_]
  · split
    next => exact ite_eq_left rfl
    next h =>
      have q : (address p r (firstBin p r+1)).N - (address p r (firstBin p r+1)).k = 0 :=
        Nat.sub_eq_zero_of_le (le_of_not_gt h)
      rw [carry,q];simp
  · intro c q e ne
    exact ite_eq_right (show c.k ≠ c.j+1 by rw [index_j q e]; exact ne)

theorem finite_rate (s t x y h : ℝ) :
    ramp s (x+h)*ramp t y/h - ramp s x*ramp t (y+h)/h = crossRate s t h x y := by
  unfold crossRate slope0 ramp
  rw [wave_add,wave_add]
  ring

theorem differential_forward (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : fuel p) (hv : ready v) (r : ℕ) :
    (∫ u, differential r s t (p,u,v) ∂coin) = bins s t r p := by
  rw [differential_int hs ht,relay_row hp hv.1,retain_row hp hv.1]
  let j := firstBin p r
  let k := lastBin p r
  let h := mesh r (p.1+p.2)
  change ramp s (((j+1:ℕ):ℝ)*h)*ramp t (((j+k+1-(j+1):ℕ):ℝ)*h)/h -
    ramp s (j*h)*ramp t (((j+k+1-j:ℕ):ℝ)*h)/h = crossRate s t h (j*h) (k*h)
  rw [show j+k+1-(j+1) = k by omega,show j+k+1-j = k+1 by omega]
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact finite_rate _ _ _ _ _


theorem skew_access (hs : 0 ≤ s) (ht : 0 ≤ t) : Access (skew s t) (fun _ => 0) := by
  refine ⟨bins s t,s+t,fun n p _ => bins_bound hs ht p n,?_,fun _ hp => bins_limit hp s t⟩
  intro n
  exact ⟨_,differential n s t,(score_meas _ _).sub (score_meas _ _),
    fun z _ => differential_bound hs ht n z,fun _ hp _ hv =>
      ⟨differential_forward hs ht hp hv n,differential_back hs ht hp hv n⟩⟩

theorem skew_probe (hs : 0 ≤ s) (ht : 0 ≤ t) : Probe (s+t) (skew s t) := by
  refine ⟨by positivity,by unfold skew;fun_prop,?_⟩
  intro p hp
  exact le_of_tendsto (bins_limit hp s t).abs (Eventually.of_forall (bins_bound hs ht p))

end PureHeat.Charges
