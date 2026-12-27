module

public import Heat.Locations
public import Heat.PairAccess

/-! Factorized momentum tests with arbitrary bounded environment coefficients. -/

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

abbrev Weights (d : ℕ) := ∀ l : Size d, SitesOf l → Env l → ℝ

structure Minor (M : ℝ) (R : Weights d) : Prop where
  nn : 0 ≤ M
  meas : ∀ l i, Measurable (R l i)
  size : ∀ l i z, |R l i z| ≤ M

structure Letter where
  eval : ℝ → ℝ
  cont : Continuous eval
  small : ∀ x > 0, |eval x| ≤ 1

instance : CoeFun Letter fun _ => ℝ → ℝ where coe := Letter.eval
abbrev Alphabet (d : ℕ) := Idx d → Letter

def blank : Letter := ⟨fun _ => 1,continuous_const,fun _ _ => (abs_of_pos one_pos).le⟩

variable {R S : Weights d} {φ : Alphabet d} {s : ℝ}

theorem Minor.spare (w : Minor M R) (E : ColumnAt l) :
    Spare E M 0 (fun i x => R l i x.1) :=
  ⟨w.nn,fun i => (w.meas l i).comp measurable_fst,fun i x _ => w.size l i x.1,
    fun _ _ _ _ _ => rfl,fun _ => ⟨∅,le_rfl,fun _ _ _ _ _ _ => rfl⟩⟩

theorem pos_at (p : Port (SitesOf l)) (hx : safe x) : 0 < value p x := by
  rcases p with ⟨b,i⟩
  cases b
  · exact (hx.1 i i).1
  · exact (hx.1 i i).2.1

def jot (a : Idx d) (v : Letter) : Panel d :=
  fun l i x => v (value (loc a l i) x.2)

theorem jot_spare (v : Letter) (h : a ∉ mates j) :
    ∀ᶠ l in volumes d, Spare (line j l) 1 2 (jot a v l) := by
  filter_upwards [spare_loc h] with l p
  refine ⟨zero_le_one,fun i => v.cont.measurable.comp ((value_meas _).comp measurable_snd),
    fun i x hx => v.small _ (pos_at _ hx),?_,?_⟩
  · intro i z x y k
    exact congrArg v.eval (k _ (p i))
  · intro e
    obtain ⟨s,k,r⟩ := few_loc a e
    exact ⟨s,k,fun i hi z x y g => congrArg v.eval (g _ (r i hi))⟩

def script (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) : Panel d :=
  fun l i x => R l i x.1 * ∏ a ∈ J, jot a (φ a) l i x

def word (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d) := total (script R J φ)

theorem script_insert (R : Weights d) (φ : Alphabet d) (h : a ∉ J) :
    script R (insert a J) φ =
    fun l i x => script R J φ l i x * jot a (φ a) l i x := by
  funext l i x
  rw [script,prod_insert h,script]
  ring

theorem Minor.reserve (w : Minor M R) (p : ∀ a ∈ J, a ∉ mates j) (φ : Alphabet d) :
    ∀ᶠ l in volumes d, Spare (line j l) M (2*J.card) (script R J φ l) := by
  induction J using Finset.induction_on with
  | empty =>
    unfold script
    simp only [card_empty,mul_zero,prod_empty,mul_one]
    exact Eventually.of_forall fun _ => w.spare _
  | @insert a J ha ih =>
    filter_upwards [ih (fun b hb => p b (mem_insert_of_mem hb)),
      jot_spare (φ a) (p a (mem_insert_self _ _))] with l k r
    rw [script_insert R φ ha,card_insert_of_notMem ha,mul_add,mul_one]
    simpa only [mul_one] using k.mul r

theorem Square.total (ht : 0 < T) (m : ∀ i, Measurable (W i))
    (p : ∀ i x, safe x.2 → |W i x| ≤ M) :
    Square T (totalOf W) := by
  have := eq_prob ht l
  have b : Measurable (totalOf W) := Finset.measurable_fun_sum _ fun i _ => m i
  refine ⟨b,bounded_lp b (C:=volumeOf l*M) ?_⟩
  filter_upwards [box_safe ht l] with x hx
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul,card_univ,volumeOf] using
    sum_le_sum (s:=univ) (fun i _ => p i x hx)

theorem Minor.word_sq (w : Minor M R) (ht : 0 < T) (l : Size d)
    (J : Finset (Idx d)) (φ : Alphabet d) : Square T (word R J φ l) := by
  have r (i) : Measurable (script R J φ l i) :=
    ((w.meas l i).comp measurable_fst).mul (Finset.measurable_fun_prod _ fun a _ =>
      (φ a).cont.measurable.comp ((value_meas _).comp measurable_snd))
  apply Square.total ht r (M:=M)
  intro i x hx
  rw [script,abs_mul,Finset.abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (w.size _ _ _)
  clear r
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [prod_insert ha]
    exact (mul_le_of_le_one_right (abs_nonneg _) ih).trans ((φ a).small _ (pos_at _ hx))

end PureHeat.Charges
