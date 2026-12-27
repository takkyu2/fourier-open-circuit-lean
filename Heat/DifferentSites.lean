module

public import Heat.PhysicalCurrents

/-! Velocities at distinct cells are orthogonal at every time difference. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Band
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {x : Box l} {a : Lift l} {z : Env l} {X Y Z : Family d}

variable {i j : SitesOf l} {h k : Fin d → ℝ} {B C L : ℝ}
  {𝒜 : Set (Family d)}

theorem own_coin {I : Type} (i : I) (w : ℝ × (I → ℝ)) : Product.resample i w i = w.1 :=
  Function.update_self _ _ _

theorem other_coin {I : Type} {i j : I} (h : i ≠ j) (w : ℝ × (I → ℝ)) :
    Product.resample i w j = w.2 j := Function.update_of_ne h.symm _ _

theorem vel_disjoint (hd : dimensions d) (ht : 0 < T) (a : Lift l)
    (t u : ℝ) (h : i ≠ j) :
    cov (lawX (SitesOf l) d T) (vel (geometry l) a.1 i t) (vel (geometry l) a.1 j u) = 0 := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  obtain ⟨_,p⟩ := vel_power hd a.2 ht i
  obtain ⟨_,q⟩ := vel_power hd a.2 ht j
  unfold cov
  rw [integral_prod (fun z => vel (geometry l) a.1 i t z * vel (geometry l) a.1 j u z)
    ((p.lp t).integrable_mul (q.lp u))]
  suffices m : ∀ x : Gas l, (∫ f, vel (geometry l) a.1 i t (x,f) *
      vel (geometry l) a.1 j u (x,f) ∂stream (SitesOf l)) = 0 by
    simp only [m,integral_zero]
  intro x
  have k : MeasurePreserving (Product.resample i) (Gate.coin.prod (stream (SitesOf l)))
      (stream (SitesOf l)) := Product.resample_preserving (fun _ : SitesOf l => Gate.coin) i
  have f := (vel_meas hd a.2 i t).comp (measurable_prodMk_left (x:=x))
  have g := (vel_meas hd a.2 j u).comp (measurable_prodMk_left (x:=x))
  rw [← expect_push k (g:=fun f => vel (geometry l) a.1 i t (x,f) *
    vel (geometry l) a.1 j u (x,f)) (f.mul g)]
  by_cases hx : safe x
  · simp only [vel,hx,ite_true,speed,own_coin,other_coin h]
    let v (i : SitesOf l) (t q : ℝ) := spinV
      (component (geometry l) a.1 true i t (mesh (geometry l) a.1 0 t x))
      (Lattice.rate (geometry l) a.1 true i t (mesh (geometry l) a.1 0 t x)) (q+t)
    change (∫ z, v i t z.1 * v j u (z.2 j) ∂Gate.coin.prod (stream (SitesOf l))) = 0
    rw [integral_prod_mul (v i t) (fun f : SitesOf l → ℝ => v j u (f j))]
    simp only [v,spinV_mean,zero_mul]
  · simp [vel,hx]

end PureHeat.Charges
