module

public import Heat.WindowSample

/-! At every observation site this labelling recovers the exact finite Gibbs sample. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open PureHeat.PL
open PureHeat.Spatial (Place dial mark dial_mp index index_inj backLink back_inj
  restrictGas stream_inj)
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {a : Lift l} {r : ℝ} {F G : Reading J → ℝ}

def watch (l : Size d) (i : SitesOf l) : Place d := ⟨l,i,⟨0,fun _ _ => by norm_num⟩⟩

def toBox (l : Size d) (i : SitesOf l) (z : Lift l × Auxiliary d) : Box l :=
  ((dial ⟨l,i,z.1⟩ z.2.1,z.2.2.1 ∘ index (watch l i)),restrictGas (watch l i) z.2.2.2)

theorem toBox_mp (ht : 0 < T) (l : Size d) (i : SitesOf l) :
    MeasurePreserving (toBox l i) ((angles l).prod (colors T d)) (equilibrium T l) := by
  have := Gate.prob ht
  have := prob_eq (Sites d) (Edge d) ht
  have := prob_eq (SitesOf l) (Wire l) ht
  have := prob_angles l
  have a := index_inj (watch l i)
  have p := stream_inj a (Gate.law T)
  have q := stream_inj (back_inj (watch l i)) coin
  have v : MeasurePreserving (restrictGas (watch l i)) (eqLaw (Sites d) (Edge d) T) (law T l) :=
    (p.prod p).prod (q.prod q)
  have k : MeasurePreserving (fun x : Paint d => x ∘ index (watch l i)) (inks d) (labelLaw l) :=
    ⟨by unfold Function.comp;fun_prop,Measure.map_infinitePi_infinitePi_of_inj
      (P:=fun _ => stream (Fin (2*d+1))) a⟩
  exact (measurePreserving_prodAssoc (angles l) (labelLaw l) (law T l)).symm.comp
    (((dial_mp l i).prod (k.prod v)).comp
      (measurePreserving_prodAssoc (angles l) uniformTime
        ((inks d).prod (eqLaw (Sites d) (Edge d) T))).symm)

theorem dial_site (i : SitesOf l) (a : Lift l) (r : ℝ) :
    tickMod ((dial ⟨l,i,a⟩ r).1 i) = tickMod r := by
  simp only [dial,mark,rotate,reset,move,Pi.add_apply]
  rw [show a.1 i + (tickMod (a.1 0-(a.1 i-r))-a.1 0) =
    tickMod (a.1 0-(a.1 i-r))-(a.1 0-a.1 i) by ring,tick_repeat]
  congr 1
  ring

end PureHeat.Charges
