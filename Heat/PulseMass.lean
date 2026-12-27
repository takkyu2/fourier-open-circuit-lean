module

public import Heat.HeatMoments

/-! A single exchange is orthogonal to every pulse-invariant function. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

open Product
variable {I E : Type*} {w : Wiring I E} {e : E}

theorem pulse_energy [Fintype I] (w : Wiring I E) (e : E) (x : Config I E) :
    Circuit.energy (pulse w e x) = Circuit.energy x := by
  have k : w.Matching (↑({e} : Finset E)) := by
    simp only [coe_singleton]
    exact ⟨Set.injOn_singleton _ _,Set.injOn_singleton _ _⟩
  have h := linear_step k 0 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (by intros; rfl) (by intros; rfl) x
  rw [sum_singleton] at h
  simp only [inc,one_mul,sub_zero,coe_singleton] at h
  rw [energy_formula,energy_formula,pulse]
  exact sub_eq_zero.mp (h.trans (by linarith [Gate.total (w.get x e)]))

theorem no_pulse (ht : 0 < T) {F : Config I E → ℝ}
    (m : Measurable F) (p : MemLp F 2 (eqLaw I E T)) (r : ∀ z, F (pulse w e z) = F z) :
    cov (eqLaw I E T) (Circuit.transfer w e) F = 0 := by
  have a := pulse_preserving w e ht
  have b : MemLp (port (E:=E) false (w.src e)) 2 (eqLaw I E T) :=
    port_L2 (t:=fun _ => T) (fun _ => ht) _ _
  have g := cov_push a (meas_port false (w.src e)) m
  have k : Circuit.transfer w e =
      fun z => port false (w.src e) z - port false (w.src e) (pulse w e z) := by
    funext z; simp [Circuit.transfer,port,pulse_mom,install,pair]
  simp only [r] at g
  have b' : MemLp (fun z => port false (w.src e) (pulse w e z)) 2 (eqLaw I E T) :=
    b.comp_measurePreserving a
  rw [k,cov_sub_left b b' p,g,sub_self]

end PureHeat.Charges
