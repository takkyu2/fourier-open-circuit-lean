module

public import Heat.TagTrace

/-! Equal-time correlations with a tag on the outgoing section. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs PureHeat.Lattice Classical
variable {X E : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r z : ℝ} {p q : ℝ → Coeff X}

open Band
variable [Fintype X] {T : ℝ} {i j : Port X}

theorem tag_reverse (hd : dimensions d) (ha : short b a) (hT : 0 < T)
    (u v : ℝ) (i j : Port X) :
    tagTrace T b a u i v j = tagTrace T b a v j u i := by
  have := prob_eq X (Links X d) hT
  have h (t r : ℝ) (k l : Port X) :
      tagTrace T b a t k r l =
        (1/T^2)*(cov (thermal X d T) (value k) (fun z => value l (mesh b a t r z)) - T*T) := by
    change cov (thermal X d T) (tag T k) (fun z => value l (mesh b a t r z)) = _
    have a₁ : MemLp (value k) 2 (thermal X d T) := port_L2 (fun _ => hT) k.1 k.2
    unfold tag
    rw [cov_mul_left,cov_sub_left a₁ (memLp_const _) (raw_lp hd ha hT t r l)]
    have p := expect_push ((ha.spacing hd).mp hT t r) (value_meas l)
    have z : cov (thermal X d T) (fun _ => T) (fun z => value l (mesh b a t r z)) = T*T := by
      unfold cov
      rw [integral_const_mul]
      exact congrArg (T*·) (p.trans (port_mean (fun _ => hT) l.1 l.2))
    rw [z]
  have w := cov_push ((ha.spacing hd).mp hT u v) (value_meas j)
    (g:=fun z => value i (mesh b a v u z)) ((value_meas i).comp ((ha.spacing hd).meas _ _))
  simp only [mesh,(ha.spacing hd).via,(ha.spacing hd).route_self] at w
  rw [h,h,← w,cov_symm]

theorem wash_atom {w : Wiring X E} {S : Set E} (hm : w.Matching S) (i j : Port X) :
    wash w S (atom i) j = wash w S (atom j) i := by
  have p := wash_self hm (atom j) (atom i)
  rw [pair_flip _ (wash w S (atom i)),pair_atom,pair_atom] at p
  exact p

theorem at_start (hd : dimensions d) (ha : short b a) (hT : 0 < T)
    (i : Port X) (c : Coeff X) :
    pairing c (answer T b a eps 0 i) =
      partialAvg (wiring b) (inside a d 0) (fun j => 1-fraction b a 0 j) c i := by
  let f := fun j => 1-fraction b a 0 j
  have h := matching hd ha 0
  have k (j : Port X) :
      tagTrace T b a (-eps) j eps = wash (wiring b) (inside a d 0) (atom j) := by
    have a₀ := washed (t:=0) hd ha (advancing hd ha hT (-eps) j) (by simp)
    simpa only [zero_add,zero_sub,starts hd ha hT] using a₀
  have r : answer T b a eps 0 i =
      partialAvg (wiring b) (inside a d 0) f (atom i) := by
    ext j
    rw [answer_eq hd ha hT,zero_add,zero_sub,starts hd ha hT,tag_reverse hd ha hT,k,
      wash_atom h,partialAvg]
    unfold f;ring
  have g (j) : f (mate (wiring b) (inside a d 0) j) = f j := by
    unfold f fraction; rw [same_shade h]
  rw [r,partial_self h g,pair_atom]

end PureHeat.Response
