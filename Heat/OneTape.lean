module

public import Heat.Contraction

/-! A single-coordinate resampling and the two time orientations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open Gate Wiring Clock Classical
variable {X E : Type*} {w : Wiring X E} {a : E → ℝ}
  {x y : Config X E} {e : E} {S : Set E} {r t u : ℝ}

open Circuit Product Function
variable {T C : ℝ} {q : ℝ} {b : Bool}

def put (b : Bool) (e : E) (s : Config X E) (q : ℝ) : Config X E :=
  if b then (s.1,s.2.1,update s.2.2 e q)
  else (s.1,update s.2.1 e q,s.2.2)

@[simp] theorem same_seed (b : Bool) (e : E) (s : Config X E) (q : ℝ) :
    seed b e (put b e s q) = q := by cases b <;> simp [seed,face,turn,put]

@[simp] theorem other_seed {c : Bool} {f : E} (h : (c,f) ≠ (b,e)) (s : Config X E) (q : ℝ) :
    seed c f (put b e s q) = seed c f s := by
  cases b <;> cases c <;> simp_all [seed,face,turn,put]

@[simp] theorem put_first (b : Bool) (e : E) (s : Config X E) (q : ℝ) :
    (put b e s q).1 = s.1 := by cases b <;> rfl

@[fun_prop] theorem seed_meas (b : Bool) (e : E) :
    Measurable (seed (X:=X) b e) := by unfold seed; cases b <;> simp only [face,turn,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem put_mp (ht : 0 < T) (b : Bool) (e : E) :
    MeasurePreserving (fun z : Config X E × ℝ => put b e z.1 z.2)
      ((eqLaw X E T).prod coin) (eqLaw X E T) := by
  have := prob_momenta (X:=X) (T:=fun _ => T) (fun _ => ht)
  let m := momenta (fun _ : X => T)
  have a := resample_preserving (fun _ : E => coin) e
  have k := measurePreserving_prodAssoc m ((stream E).prod (stream E)) coin
  have u := (measurePreserving_prodAssoc (stream E) (stream E) coin)
  have v := a.comp Measure.measurePreserving_swap
  cases b
  · exact ((MeasurePreserving.id m).prod
      ((v.prod (MeasurePreserving.id (stream E))).comp
        (((measurePreserving_prodAssoc (stream E) coin (stream E)).symm MeasurableEquiv.prodAssoc).comp
          (((MeasurePreserving.id (stream E)).prod Measure.measurePreserving_swap).comp u)))).comp k
  · exact ((MeasurePreserving.id m).prod (((MeasurePreserving.id (stream E)).prod v).comp u)).comp k

theorem face_safe (b : Bool) (g : safe x) : safe (face b x) := by
  cases b
  · exact turn_safe g
  · exact g

theorem put_safe (b : Bool) (e : E) (g : safe x) (u : ready q) : safe (put b e x q) := by
  cases b
  · refine ⟨g.1,?_,g.2.2⟩
    intro f;by_cases h : f=e <;> simp [put,h,u,g.2.1]
  · refine ⟨g.1,g.2.1,?_⟩
    intro f;by_cases h : f=e <;> simp [put,h,u,g.2.2]

theorem put_close (b : Bool) (e : E) (g : safe x) (u : ready q) :
    Close e 1 (face b x) (face b (put b e x q)) := by
  have a := face_safe b g
  have c := face_safe b (put_safe b e g u)
  refine ⟨a,c,by cases b <;> rfl,by cases b <;> rfl,?_,?_⟩
  · intro f hf
    exact (other_seed (b:=b) (c:=b) (e:=e) (f:=f) (by simp [hf]) x q).symm
  · obtain ⟨i,j⟩ := (a.2.2 e).1
    obtain ⟨k,l⟩ := (c.2.2 e).1
    rw [abs_le];constructor <;> linarith

def along (b : Bool) (t : ℝ) (n : ℕ) := if b then t + n + 1 else t - n - 1

theorem put_route (hs : Spaced w a) (b : Bool) (e : E) (t : ℝ) (n : ℕ)
    (g : safe x) (u : ready q) :
    Close e ((1/2)^n) (face b (route w a t (along b t n) x))
      (face b (route w a t (along b t n) (put b e x q))) := by
  have k {r s : ℝ} (h : r + n + 1 = s) : 1 * shrink a e r s ≤ (1/2)^n := by
    rw [one_mul,shrink]
    have p := abs_le.mp (returns_error a e (show r ≤ s by linarith [(Nat.cast_nonneg (α:=ℝ) n)]))
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact_mod_cast (show (n:ℝ) ≤ (returns a e r s).card by linarith)
  cases b
  · exact (history (put_close false e g u) hs
      (show t-n-1 ≤ t by linarith [(Nat.cast_nonneg (α:=ℝ) n)])).mono (k (by ring))
  · exact ((put_close true e g u).future hs
      (show t ≤ t+n+1 by linarith [(Nat.cast_nonneg (α:=ℝ) n)])).mono (k (by ring))

end PureHeat.Charges
