module

public import Heat.Phase

/-! Every lag of the heat versus physical stretch block vanishes by integration over the circle. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Circuit Band Classical Real Process

theorem circle (f : ℝ → ℝ) (hp : Function.Periodic f (2*π)) (hz : (∫ θ in 0..2*π, f θ) = 0)
    (t : ℝ) : (∫ θ, f (2*π*(θ+t)) ∂Gate.coin) = 0 := by
  have p : Function.Periodic (fun u => f (2*π*u)) 1 := by
    intro x
    dsimp only
    rw [mul_add,mul_one,hp]
  have he : Set.Ioo (0:ℝ) 1 =ᵐ[volume] Set.Ioc 0 1 := by
    have hn : ∀ᵐ (x : ℝ) ∂volume, x ≠ 1 := by simp [ae_iff]
    filter_upwards [hn] with x hx
    exact and_congr Iff.rfl (lt_iff_le_and_ne.trans (and_iff_left hx))
  rw [Gate.coin,Gate.unit,setIntegral_congr_set he,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right (fun u => f (2*π*u)) t,
    zero_add,add_comm 1,p.intervalIntegral_add_eq _ 0,zero_add,
    intervalIntegral.integral_comp_mul_left f (by positivity : (2:ℝ)*π ≠ 0),mul_zero,mul_one,hz,smul_zero]

theorem spinV_mean (x v t : ℝ) : (∫ θ, spinV x v (θ+t) ∂Gate.coin) = 0 := by
  have h₁ := circle cos (fun _ => cos_add_two_pi _) (by rw [integral_cos];simp) t
  have h₂ := circle sin (fun _ => sin_add_two_pi _) (by rw [integral_sin];simp) t
  have i (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun θ => f (2*π*(θ+t))) Gate.coin :=
    ((show Continuous (fun θ => f (2*π*(θ+t))) by fun_prop).integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  unfold spinV
  rw [integral_sub ((i cos continuous_cos).const_mul _) ((i sin continuous_sin).const_mul _),
    integral_const_mul,integral_const_mul,h₁,h₂,mul_zero,mul_zero,sub_zero]

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {T : ℝ}

theorem vel_mean (b : Moves X d) (a : X → ℝ) (i : X) (t : ℝ) (z : PhaseSpace X d) :
    (∫ φ, vel b a i t (z,φ) ∂stream X) = 0 := by
  by_cases hz : safe z
  · simp only [vel,hz,ite_true,speed]
    have h (x v) : Measurable (fun θ => spinV x v (θ+t)) := by unfold spinV; fun_prop
    rw [expect_push (stream_eval i) (h _ _),spinV_mean]
  · simp [vel,hz]

theorem series_shift {E : Type*} {a : E → ℝ} {w : Wiring X E} (hs : Spaced w a)
    (F : ℝ → ℝ) (e : E) (t : ℝ) (z : Config X E) :
    train w a F e (t+1) (t+1) z = train w a F e t t z := by
  simp only [Band.sample hs,tone_period,show t+1-eps = t-eps+1 by ring,route_period hs]

theorem speed_period (hd : dimensions d) (ha : short b a) (i : X) (r t : ℝ) (z : PhaseSpace X d) :
    speed b a i r (t+1) z = speed b a i r t z := by
  simp only [speed,spinV,component,rate,partialFlow,current,series_shift (ha.spacing hd),
    show 2*π*(r+(t+1)) = 2*π*(r+t)+2*π by ring,cos_add_two_pi,sin_add_two_pi]

def oneStep (b : Moves X d) (a : X → ℝ) (z : StateX X d) :=
  (mesh b a 0 1 z.1,z.2)

theorem oneStep_mp [Countable X] (hd : dimensions d) (ha : short b a) (ht : 0 < T) :
    MeasurePreserving (oneStep b a) (lawX X d T) (lawX X d T) := by
  have := prob_eq X (Links X d) ht
  exact ((ha.spacing hd).mp ht 0 1).prod (MeasurePreserving.id _)

theorem vel_period (hd : dimensions d) (ha : short b a) (i : X) (t : ℝ) (z : StateX X d) :
    vel b a i (t+1) z = vel b a i t (oneStep b a z) := by
  have hs := ha.spacing hd
  have k : safe (mesh b a 0 1 z.1) ↔ safe z.1 := by
    refine ⟨fun h => ?_,mesh_safe hd ha 0 1⟩
    have g := mesh_safe hd ha 1 0 h
    rwa [mesh,hs.via,hs.route_self] at g
  have e := route_period hs 0 t
  rw [zero_add] at e
  simp only [vel,oneStep,k,speed_period hd ha]
  rw [mesh,← hs.via 0 1 (t+1),e]

variable [Fintype X]

theorem moving_power (hd : dimensions d) (ha : short b a) (ht : 0 < T) (c : X → ℝ) :
    ∃ B, Power (lawX X d T) (moving b a c) B := by
  apply power_sum univ (f := fun i t z => c i * vel b a i t z)
  intro i _
  obtain ⟨B,p⟩ := vel_power hd ha ht i
  exact ⟨_,p.scale _⟩

theorem moving_steady (hd : dimensions d) (ha : short b a) (ht : 0 < T) (c : X → ℝ) :
    Steady (lawAll X d T) (shift (moving b a c)) := by
  have := prob_eq X (Links X d) ht
  obtain ⟨B,p⟩ := moving_power hd ha ht c
  apply p.steady
  intro v w
  have e (r) : moving b a c (r+1) = fun z => moving b a c r (oneStep b a z) := by
    ext z; simp only [moving,vel_period hd ha]
  rw [e,e,cov_push (oneStep_mp hd ha ht) (slice_meas p.meas _) (slice_meas p.meas _)]

theorem heat_power (hd : dimensions d) (ha : short b a) (ht : 0 < T) (h : Fin d → ℝ) :
    ∃ B, Power (lawX X d T) (heat b a h) B := by
  obtain ⟨B,p⟩ := powers hd ha ht h
  exact ⟨B,p.pull measurePreserving_fst⟩

theorem decouple (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (c : X → ℝ) : Separate (lawX X d T) (heat b a h) (moving b a c) := by
  have := prob_eq X (Links X d) ht
  obtain ⟨B,p⟩ := heat_power hd ha ht h
  intro t u
  have l (i : X) (_ : i ∈ (univ : Finset X)) :
      MemLp (fun z => c i * vel b a i u z) 2 (lawX X d T) := by
    obtain ⟨C,q⟩ := vel_power hd ha ht i
    exact (q.lp u).const_mul _
  unfold moving
  rw [cov_sum_right univ (p.lp t) l]
  apply sum_eq_zero; intro i hi
  obtain ⟨C,q⟩ := vel_power hd ha ht i
  rw [cov_mul_right]
  have e : cov (lawX X d T) (heat b a h t) (vel b a i u) = 0 := by
    unfold cov
    rw [integral_prod (fun z => heat b a h t z * vel b a i u z) ((p.lp t).integrable_mul (q.lp u))]
    simp only [heat,integral_const_mul,vel_mean,mul_zero,integral_zero]
  rw [e,mul_zero]

end PureHeat.Lattice
