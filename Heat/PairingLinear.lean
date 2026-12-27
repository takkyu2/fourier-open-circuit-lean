module

public import Heat.AllTimes

/-! Elementary linear operations on thermodynamic pairings. -/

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

variable {a c : Idx d} {j k : Edge d} {J : Finset (Idx d)} {U : Finset (Edge d)}

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

variable {X₁ X₂ Y₁ Y₂ : Family d}

theorem InL2.plus (f : InL2 T X) (g : InL2 T Y) : InL2 T (X+Y) :=
  (f.and g).mono fun _ h => h.1.plus h.2

theorem InL2.minus (f : InL2 T X) (g : InL2 T Y) : InL2 T (X-Y) :=
  (f.and g).mono fun _ h => h.1.minus h.2

theorem InL2.mul (f : InL2 T X) (c : ℝ) : InL2 T (c • X) :=
  f.mono fun _ h => h.scale c

theorem InL2.read (f : InL2 T X) (hd : dimensions d) (ht : 0 < T) (s : ℝ) :
    InL2 T (Charges.read s X) :=
  f.mono fun l h => h.pull (slide_mp hd ht l 0 s)

theorem Minor.l2 (w : Minor M R) (ht : 0 < T) (J : Finset (Idx d)) (φ : Alphabet d) :
    InL2 T (word R J φ) :=
  Eventually.of_forall fun l => w.word_sq ht l J φ

theorem Same.plus (p : Same T X X₁ Y₁) (q : Same T X X₂ Y₂)
    (x : InL2 T X) (a : InL2 T X₁) (b : InL2 T Y₁) (c : InL2 T X₂) (e : InL2 T Y₂) :
    Same T X (X₁+X₂) (Y₁+Y₂) := by
  unfold Same at *
  have r := p.add q
  rw [add_zero] at r
  refine r.congr' ?_
  filter_upwards [x,a,b,c,e] with l f g h k v
  change _ = innerV T (X l) (fun z => X₁ l z + X₂ l z) - innerV T (X l) (fun z => Y₁ l z + Y₂ l z)
  unfold innerV
  rw [cov_add_right f.lp g.lp k.lp,cov_add_right f.lp h.lp v.lp]
  ring

theorem Same.mul (p : Same T X Y Z) (c : ℝ) : Same T X (c • Y) (c • Z) := by
  unfold Same at *
  have r := p.const_mul c
  rw [mul_zero] at r
  refine r.congr fun l => ?_
  simp only [innerV,cov,Pi.smul_apply,smul_eq_mul,mul_left_comm (X l _ ) c,integral_const_mul]
  ring

end PureHeat.Charges
