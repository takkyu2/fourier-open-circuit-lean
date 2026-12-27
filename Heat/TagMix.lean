module

public import Heat.TagTrace

/-! An equilibrium energy measurement as a mixture of the two tagged cuts. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs PureHeat.Lattice Classical
variable {X E : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r z : ℝ} {p q : ℝ → Coeff X}

open Band
variable [Fintype X] {T : ℝ} {i j : Port X}

def pulseTag (T : ℝ) (b : Moves X d) (a : X → ℝ) (i : Port X) (s : PhaseSpace X d) :=
  (1/T^2)*(observing b a 0 0 i s - T)

def response (T : ℝ) (b : Moves X d) (a : X → ℝ) (t : ℝ) (i j : Port X) :=
  cov (thermal X d T) (pulseTag T b a i) (observing b a 0 t j)

omit [Fintype X] in
theorem dynamic (hd : dimensions d) (ha : short b a) (t u v : ℝ) (i : Port X)
    (s : PhaseSpace X d) :
    observing b a u v i (mesh b a t u s) = observing b a t v i s := by
  simp only [observing,mesh,(ha.spacing hd).via]

theorem raw_cross (hd : dimensions d) (ha : short b a) (hT : 0 < T)
    (u t : ℝ) (i j : Port X) :
    cov (thermal X d T) (fun z => tag T i (mesh b a 0 u z)) (observing b a 0 t j) =
      answer T b a u t i j := by
  have e : Measurable (observing b a u t j) :=
    (meas_component hd ha _ _ _).comp ((ha.spacing hd).meas _ _)
  have h := cov_push ((ha.spacing hd).mp hT 0 u) (f:=tag T i) (by unfold tag;fun_prop) e
  simp only [show ∀ z, observing b a u t j (route (wiring b) (phase d a) 0 u z) =
    observing b a 0 t j z from dynamic hd ha _ _ _ _] at h
  exact h

omit [Fintype X] in
theorem pulse_mix (hd : dimensions d) (ha : short b a) (T : ℝ) (i : Port X) (s : PhaseSpace X d) :
    pulseTag T b a i s = (1-fraction b a 0 i)*tag T i (mesh b a 0 (-eps) s) +
      fraction b a 0 i*tag T i (mesh b a 0 eps s) := by
  rw [pulseTag,observed hd ha,zero_add,zero_sub,tag,tag];ring

theorem response_mix (hd : dimensions d) (ha : short b a) (hT : 0 < T)
    (t : ℝ) (i j : Port X) :
    response T b a t i j =
      (1-fraction b a 0 i)*answer T b a (-eps) t i j +
        fraction b a 0 i*answer T b a eps t i j := by
  have := prob_eq X (Links X d) hT
  have l (r) : MemLp (fun z => tag T i (mesh b a 0 r z)) 2 (thermal X d T) :=
    (tag_lp hT i).comp_measurePreserving ((ha.spacing hd).mp hT _ _)
  rw [response,funext (pulse_mix hd ha T i),cov_add_left ((l _).const_mul _)
    ((l _).const_mul _) (observed_lp hd ha hT _ _ _),cov_mul_left,cov_mul_left,
    raw_cross hd ha hT,raw_cross hd ha hT]

theorem pair_response (hd : dimensions d) (ha : short b a) (hT : 0 < T)
    (t : ℝ) (i : Port X) (c : Coeff X) :
    pairing c (response T b a t i) =
      (1-fraction b a 0 i)*pairing c (answer T b a (-eps) t i) +
        fraction b a 0 i*pairing c (answer T b a eps t i) := by
  unfold pairing
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [response_mix hd ha hT];ring

theorem convex_error {x y p v ε : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (f : |x-v| ≤ ε) (g : |y-v| ≤ ε) :
    |(1-p)*x+p*y-v| ≤ ε := by
  rw [show (1-p)*x+p*y-v = (1-p)*(x-v)+p*(y-v) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg h.1]
  linarith [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr h.2),mul_le_mul_of_nonneg_left g h.1]

end PureHeat.Response
