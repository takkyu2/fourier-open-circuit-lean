module

public import Heat.Conductivity

/-! The two physical energies, and their exact continuity equations along a trajectory. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Circuit Band Classical

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u v : ℝ}

theorem cell_rate (b : Moves X d) (a : X → ℝ) (i : X) (t : ℝ) (z : PhaseSpace X d) :
    rate b a false i t z + rate b a true i t z =
      ∑ j, (bond b a ((b j).symm i) j t z - bond b a i j t z) := by
  simp [rate,orientation,sumAt,Fintype.sum_prod_type,localWire,wire,bond,
    sum_add_distrib,sum_sub_distrib]
  ring

theorem short.sumAt_active (hd : dimensions d) (ha : short b a) (h : u ≤ t+step)
    {e : Links X d} (he : e ∈ active (phase d a) t u) (side : Bool)
    {F : Links X d → ℝ} (hf : ∀ f, f ∉ active (phase d a) t u → F f = 0) :
    sumAt b F side (endAt b side e) = F e := by
  unfold sumAt
  rw [sum_eq_single_of_mem e.2 (mem_univ _),localWire,wire_end]
  intro p _ ne
  apply hf
  intro hp
  have hm := (ha.spacing hd).active_matching h
  have g : Set.InjOn (endAt b side) (active (phase d a) t u) := by
    cases side
    · exact hm.1
    · exact hm.2
  have eq := g hp he (end_wire ..)
  exact ne (congrArg Prod.snd eq)

theorem sumAt_off {side : Bool} {i : X} {S : Set (Links X d)}
    (he : ¬Wiring.onPort (endAt b side) S i)
    {F : Links X d → ℝ} (hf : ∀ f, f ∉ S → F f = 0) : sumAt b F side i = 0 :=
  sum_eq_zero fun _ _ => hf _ (fun hy => he ⟨_,hy,end_wire ..⟩)

theorem jump (side : Bool) (b : Moves X d) (S : Set (Links X d)) (hm : (wiring b).Matching S)
    {e : Links X d} (he : e ∈ S) (z : PhaseSpace X d) :
    port side (endAt b side e) ((wiring b).update S Gate.scatter z) -
    port side (endAt b side e) z = orientation side * transfer (wiring b) e z := by
  let w := wiring b
  have eq := hm.get_update z Gate.scatter he
  cases side
  · change (w.get (w.update S Gate.scatter z) e).1.1 - (w.get z e).1.1 =
      -1 * delta (w.get z e)
    rw [eq,delta]; ring
  · change (w.get (w.update S Gate.scatter z) e).1.2 - (w.get z e).1.2 = 1 * delta (w.get z e)
    rw [eq,delta]; linarith [Gate.total (w.get z e)]

theorem untouched {side : Bool} {i : X} {S : Set (Links X d)}
    (he : ¬Wiring.onPort (endAt b side) S i) (z : PhaseSpace X d) :
    port side i ((wiring b).update S Gate.scatter z) = port side i z := by
  cases side
  · exact Wiring.off_src z Gate.scatter he
  · exact Wiring.off_dst z Gate.scatter he

theorem balance_port (hd : dimensions d) (ha : short b a)
    (side : Bool) (i : X) (ht : t ≤ u) (s : PhaseSpace X d) :
    port side i (mesh b a t u s) - port side i s = orientation side *
      sumAt b (fun e => onWire (wiring b) (phase d a) (fun _ => delta) t u e s) side i := by
  have hs := ha.spacing hd
  revert s
  refine byIntervals (fun r v => ∀ z, port side i (mesh b a r v z) - port side i z =
    orientation side * sumAt b (fun e => onWire (wiring b) (phase d a) (fun _ => delta) r v e z)
      side i) ?_ ?_ ht
  · intro t u h k z
    let S := active (phase d a) t u
    let F := fun e => onWire (wiring b) (phase d a) (fun _ => delta) t u e z
    have hf (e) (he : e ∉ S) : F e = 0 := by
      unfold F
      rw [hs.wire_small _ k,ite_eq_right he]
    rw [mesh,hs.run h k]
    by_cases q : Wiring.onPort (endAt b side) S i
    · obtain ⟨e,he,rfl⟩ := q
      rw [ha.sumAt_active hd k he side hf]
      unfold F
      rw [hs.wire_small _ k,ite_eq_left he]
      exact jump side _ _ (hs.active_matching k) he z
    · rw [untouched q,sumAt_off q hf,sub_self,mul_zero]
  · intro t u v h k a₁ a₂ z
    specialize a₂ (mesh b a t u z)
    specialize a₁ z
    simp only [mesh,hs.via] at a₂
    simp only [sumAt,hs.wire_add _ h k,sum_add_distrib,mul_add,mesh] at *
    linarith

theorem rate_cont (hd : dimensions d) (ha : short b a) (side : Bool) (i : X) (r : ℝ)
    (z : PhaseSpace X d) : Continuous (fun t => rate b a side i t (mesh b a r t z)) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => current_cont (ha.spacing hd) _ _ _)

theorem amount (hd : dimensions d) (ha : short b a) (side : Bool) (i : X)
    (ht : t ≤ u) (s : PhaseSpace X d) :
    (∫ r in t..u, rate b a side i r (mesh b a t r s)) =
    component b a side i u (mesh b a t u s) - component b a side i t s := by
  have hs := ha.spacing hd
  let F := fun p r => current (wiring b) (phase d a) (localWire b side i p) r (mesh b a t r s)
  have g (p) : Continuous (F p) := current_cont hs _ _ _
  unfold rate component sumAt
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (f := F)
    (fun p _ => (g p).intervalIntegrable _ _)]
  have eq := balance_port hd ha side i ht s
  simp only [F,mesh,integral_edge hs _ ht,sum_add_distrib,sum_sub_distrib,mul_add,mul_sub]
  unfold sumAt mesh at eq
  linarith

theorem integral_rate (hd : dimensions d) (ha : short b a) (side : Bool) (i : X)
    (r t u : ℝ) (s : PhaseSpace X d) :
    (∫ v in t..u, rate b a side i v (mesh b a r v s)) =
    component b a side i u (mesh b a r u s) - component b a side i t (mesh b a r t s) := by
  have e (v w : ℝ) (h : v ≤ w) := amount hd ha side i h (mesh b a r v s)
  simp only [mesh,(ha.spacing hd).via] at e
  rcases le_total t u with h|h
  · exact e _ _ h
  · rw [intervalIntegral.integral_symm,neg_eq_iff_eq_neg,neg_sub]
    exact e _ _ h

theorem energy_deriv (hd : dimensions d) (ha : short b a) (side : Bool) (i : X)
    (r t : ℝ) (s : PhaseSpace X d) :
    HasDerivAt (fun u => component b a side i u (mesh b a r u s))
      (rate b a side i t (mesh b a r t s)) t := by
  have eq : (fun u => component b a side i u (mesh b a r u s)) =
      fun u => (∫ v in r..u, rate b a side i v (mesh b a r v s)) +
        component b a side i r (mesh b a r r s) := by
    ext1 u
    rw [integral_rate hd ha,sub_add_cancel]
  have c := rate_cont hd ha side i r s
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).add_const _

theorem continuity_eq (hd : dimensions d) (ha : short b a) (i : X) (r t : ℝ)
    (s : PhaseSpace X d) :
    HasDerivAt (fun u => cell b a i u (mesh b a r u s))
      (∑ j, (bond b a ((b j).symm i) j t (mesh b a r t s) -
        bond b a i j t (mesh b a r t s))) t := by
  rw [← cell_rate]
  exact (energy_deriv hd ha false i r t s).add (energy_deriv hd ha true i r t s)

theorem meas_component (hd : dimensions d) (ha : short b a) (side : Bool) (i : X) (t : ℝ) :
    Measurable (component b a side i t) :=
  (meas_port side i).add (measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ =>
    train_meas (ha.spacing hd) _ _ _ _))

theorem meas_rate (hd : dimensions d) (ha : short b a) (side : Bool) (i : X) (t : ℝ) :
    Measurable (rate b a side i t) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun _ _ =>
    train_meas (ha.spacing hd) _ _ _ _)

theorem sum_ports [Fintype X] (b : Moves X d) (F : Links X d → ℝ) (side : Bool) :
    ∑ i, sumAt b F side i = ∑ e, F e := by
  let B : Links X d ≃ Links X d :=
    { toFun := fun p => localWire b side p.1 p.2
      invFun := fun e => (endAt b side e,e.2)
      left_inv := by rintro ⟨i,j,k⟩; exact Prod.ext (end_wire ..) rfl
      right_inv := fun e => wire_end b side e }
  rw [← B.sum_comp F,Fintype.sum_prod_type]; rfl

theorem sum_cells [Fintype X] (b : Moves X d) (a : X → ℝ) (t : ℝ) (s : PhaseSpace X d) :
    ∑ i, cell b a i t s = Circuit.energy s := by
  simp only [cell,component,Circuit.energy,sum_add_distrib,← mul_sum,sum_ports,port,
    orientation,Bool.false_eq_true,ite_false,ite_true]
  ring

end PureHeat.Lattice
