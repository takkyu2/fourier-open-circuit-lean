module

public import Heat.Outside

/-! Changing a single unused coordinate can only affect the incident momenta in one matching. -/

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

theorem write_eq {I J : Type*} (v : J → I) (s : Set J)
    {f g : J → ℝ} {p q : I → ℝ} (e : J) (i : I) (k : v e ≠ i)
    (w : ∀ b, b ≠ e → f b = g b) (r : p = q) :
    Wiring.write v s f p i = Wiring.write v s g q i := by
  by_cases u : Wiring.onPort v s i
  · have c : u.choose ≠ e := by
      intro h
      exact k (h ▸ u.choose_spec.2)
    rw [Wiring.write,Wiring.write,dite_eq_left u,dite_eq_left u,w _ c]
  · rw [Wiring.write,Wiring.write,dite_eq_right u,dite_eq_right u,r]

theorem one_edit (S : Set (Wire l)) (A : State → State) (b : Bool)
    (e : Wire l) (x : Gas l) (q : ℝ) :
    edit e ((net l).update S A (put b e x q)) ((net l).update S A x) := by
  have k (f) (h : f ≠ e) : (net l).get (put b e x q) f = (net l).get x f :=
    look_other h q
  rintro ⟨j,i⟩ h
  cases j
  · have w : (net l).src e ≠ i := by intro u;apply h;simp [dual,Stats.A,u]
    exact write_eq (net l).src S (f:=fun f => (A ((net l).get (put b e x q) f)).1.1)
      (g:=fun f => (A ((net l).get x f)).1.1) e i w (fun f r => by rw [k f r])
      (congrArg Prod.fst (put_first b e x q))
  · have w : (net l).dst e ≠ i := by intro u;apply h;simp [dual,Stats.B,u]
    exact write_eq (net l).dst S (f:=fun f => (A ((net l).get (put b e x q) f)).1.2)
      (g:=fun f => (A ((net l).get x f)).1.2) e i w (fun f r => by rw [k f r])
      (congrArg Prod.snd (put_first b e x q))


theorem edit_path (hd : dimensions d) (q : |u-t| ≤ step)
    (b : Bool) (e : Wire l) (z : Env l) (x : Gas l) (r : ℝ) :
    edit e (path t u z (put b e x r)) (path t u z x) := by
  have s := z.1.2.spacing hd
  unfold path mesh
  rcases le_total t u with h|h
  · rw [s.run h (by linarith [(abs_le.mp q).2])]
    exact one_edit _ _ _ _ _ _
  · rw [past s h (by linarith [(abs_le.mp q).1]),past s h (by linarith [(abs_le.mp q).1])]
    exact one_edit _ _ _ _ _ _

theorem Spare.travel (h : Spare E M n W) (hd : dimensions d) (q : |u-t| ≤ step) (b : Bool) :
    Shield b E M n (fun i x => W i (slide t u x)) := by
  refine ⟨h.nn,fun i => (h.meas i).comp (slide_mp hd zero_lt_one l t u).measurable,
    fun i x hx => h.size i _ (path_safe hd x.1 t u hx),?_,?_⟩
  · intro i z x r
    exact h.own i z _ _ (edit_path hd q b _ _ _ _)
  · intro z f
    obtain ⟨s,g,k⟩ := h.rest f
    exact ⟨s,g,fun i hi x r => k i hi z _ _ (edit_path hd q b _ _ _ _)⟩


theorem Spare.frame (h : Spare E M n W) (hd : dimensions d) (p : t ≤ u) (q : u ≤ t+step)
    (a : Aligned E) (r : ∀ i x, E i ∉ hits x.1 t u → W i x = 0) :
    Frame t u E M n W :=
  ⟨p,q,a.inj,h.shield false,h.travel hd (abs_le.mpr (by constructor <;> linarith [step_pos])) true,r⟩

theorem Spare.hybrid (h : Spare E M n W) (k : Spare E B m V)
    (hd : dimensions d) (p : t ≤ u) (q : u ≤ t+step) (a : Aligned E)
    (r : ∀ i x, E i ∉ hits x.1 t u → W i x = 0) :
    Frame t u E (M*B) (n+m) (fun i x => W i x * V i (slide t u x)) := by
  have d₁ : |t-u| ≤ step := abs_le.mpr (by constructor <;> linarith [step_pos])
  have d₂ : |u-t| ≤ step := by rwa [abs_sub_comm]
  refine ⟨p,q,a.inj,(h.shield false).mul (k.travel hd d₂ false),?_,?_⟩
  · simp only [slide_via hd,slide_self hd]
    exact (h.travel hd d₁ true).mul (k.shield true)
  · intro i x z
    rw [r i x z,zero_mul]

end PureHeat.Charges
