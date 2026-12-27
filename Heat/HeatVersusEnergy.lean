module

public import Heat.PulseMass

/-! Orthogonality to arbitrary functions of total energy at each fixed environment. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

theorem current_against (hd : dimensions d) (ht : 0 < T) (a : Lift l)
    (t : ℝ) (h : Fin d → ℝ) {F : Gas l → ℝ} (m : Measurable F) (p : MemLp F 2 (law T l))
    (r : ∀ x y, Circuit.energy x = Circuit.energy y → F x = F y) :
    cov (law T l) (Lattice.path (geometry l) a.1 h t) F = 0 := by
  let w := wiring (geometry l)
  let q := phase d a.1
  let c := fun (e : Links (SitesOf l) d) => drive h e * tone q g t e
  let R := mesh (geometry l) a.1 0 (t-eps)
  let V := fun (e : Links (SitesOf l) d) (x : Gas l) =>
    c e * Circuit.transfer w e (R x)
  have s := a.2.spacing hd
  have u : MeasurePreserving R (law T l) (law T l) := s.mp ht 0 (t-eps)
  have dR (x) : F (R x) = F x := r _ _ (conservation s _ _ x)
  have e : Lattice.path (geometry l) a.1 h t = fun x => ∑ e, V e x := by
    funext x
    simp only [Lattice.path,J,flux,Band.current,Band.sample s,s.via,V,c,w,R,q,mesh,mul_assoc]
  have k e (_ : e ∈ univ) : MemLp (V e) 2 (law T l) :=
    ((transfer_L2 w e ht).comp_measurePreserving u).const_mul _
  rw [e,cov_sum_left univ k p]
  refine sum_eq_zero fun f _ => ?_
  have z := cov_push u (measurable_transfer w f) m
  simp only [dR] at z
  unfold V
  rw [cov_mul_left,z,no_pulse ht m p (fun x => r _ _ (pulse_energy w f x)),mul_zero]

end PureHeat.Charges
