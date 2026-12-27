module

public import Heat.Selectors

/-! Partially advanced products are admissible for the two erasure estimates. -/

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

def chooseBy (A : SitesOf l → Env l → Prop) (W V : Window l) : Window l :=
  fun i x => if A i x.1 then W i x else V i x

theorem Shield.ite (h : Shield b E M n W) (k : Shield b E M m V)
    {P : SitesOf l → Env l → Prop} (q : ∀ i, MeasurableSet {z | P i z}) :
    Shield b E M (n+m) (chooseBy P W V) := by
  refine ⟨h.nn,fun i => Measurable.ite (measurable_fst (q i)) (h.meas i) (k.meas i),?_,?_,?_⟩
  · intro i x hx
    unfold chooseBy
    split
    · exact h.size i x hx
    · exact k.size i x hx
  · intro i z x q
    simp only [chooseBy,h.fixed,k.fixed]
  · intro z e
    obtain ⟨s,hs,u⟩ := h.rare z e
    obtain ⟨t,ht,v⟩ := k.rare z e
    refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add hs ht),?_⟩
    intro i hi x q
    simp only [chooseBy,u i (fun p => hi (mem_union_left _ p)) x q,
      v i (fun p => hi (mem_union_right _ p)) x q]

def part (t u : ℝ) (U : Finset (Edge d)) (a : Idx d) (v : Letter) : Panel d :=
  fun l => chooseBy (selected t u U a) (observe t u (jot a v) l) (jot a v l)

def mixed (t u : ℝ) (U : Finset (Edge d)) (R : Weights d)
    (J : Finset (Idx d)) (φ : Alphabet d) : Panel d :=
  fun l i x => R l i x.1 * ∏ a ∈ J, part t u U a (φ a) l i x

def Both (t u : ℝ) (E : ColumnAt l) (M : ℝ) (n : ℕ) (W : Window l) :=
  Shield false E M n W ∧ Shield true E M n (fun i x => W i (slide u t x))

theorem part_both (hd : dimensions d) (p : t ≤ u) (q : u ≤ t+step)
    (U : Finset (Edge d)) (v : Letter) (h : a ∉ mates j) :
    ∀ᶠ l in volumes d, Both t u (line j l) 1 4 (part t u U a v l) := by
  filter_upwards [jot_spare v h] with l k
  have d₁ : |t-u| ≤ step := abs_le.mpr (by constructor <;> linarith [step_pos])
  have d₂ : |u-t| ≤ step := by rwa [abs_sub_comm]
  refine ⟨(k.travel hd d₂ false).ite (k.shield false) (select_meas t u U a),?_⟩
  unfold part observe chooseBy
  simp only [slide_via hd,slide_self hd]
  exact (k.shield true).ite (k.travel hd d₁ true) (select_meas t u U a)


theorem Both.mul (h : Both t u E M n W) (k : Both t u E B m V) :
    Both t u E (M*B) (n+m) (fun i x => W i x * V i x) :=
  ⟨h.1.mul k.1,h.2.mul k.2⟩

theorem mix_insert (t u : ℝ) (U : Finset (Edge d)) (R : Weights d) (φ : Alphabet d)
    (h : a ∉ J) : mixed t u U R (insert a J) φ =
      fun l i x => mixed t u U R J φ l i x * part t u U a (φ a) l i x := by
  funext l i x
  rw [mixed,prod_insert h,mixed]
  ring

theorem Minor.mix_both (w : Minor M R) (hd : dimensions d) (p : t ≤ u) (q : u ≤ t+step)
    (U : Finset (Edge d)) (r : ∀ a ∈ J, a ∉ mates j) (φ : Alphabet d) :
    ∀ᶠ l in volumes d, Both t u (line j l) M (4*J.card) (mixed t u U R J φ l) := by
  induction J using Finset.induction_on with
  | empty =>
    unfold mixed
    simp only [card_empty,mul_zero,prod_empty,mul_one]
    exact Eventually.of_forall fun _ =>
      ⟨(w.spare _).shield false,(w.spare _).shield true⟩
  | @insert a J ha ih =>
    filter_upwards [ih (fun b hb => r b (mem_insert_of_mem hb)),
      part_both hd p q U (φ a) (r a (mem_insert_self _ _))] with l k s
    rw [mix_insert _ _ U R φ ha,card_insert_of_notMem ha,mul_add,mul_one]
    simpa only [mul_one] using k.mul s

theorem Minor.mix_sq (w : Minor M R) (hd : dimensions d) (ht : 0 < T)
    (t u : ℝ) (U : Finset (Edge d)) (l : Size d) (J : Finset (Idx d)) (φ : Alphabet d) :
    Square T (total (mixed t u U R J φ) l) := by
  have r (a) (i) : Measurable (jot a (φ a) l i) :=
    (φ a).cont.measurable.comp ((value_meas _).comp measurable_snd)
  have q (a) (i) : Measurable (part t u U a (φ a) l i) :=
    Measurable.ite (measurable_fst (select_meas t u U a i))
      ((r a i).comp (slide_mp hd ht l t u).measurable) (r a i)
  apply Square.total ht (M:=M)
  · exact fun i => ((w.meas l i).comp measurable_fst).mul
      (Finset.measurable_fun_prod _ fun a _ => q a i)
  intro i x hx
  rw [mixed,abs_mul,Finset.abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (w.size _ _ _)
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [prod_insert ha]
    refine (mul_le_of_le_one_right (abs_nonneg _) ih).trans ?_
    unfold part chooseBy
    split
    · exact (φ a).small _ (pos_at _ (path_safe hd x.1 t u hx))
    · exact (φ a).small _ (pos_at _ hx)

end PureHeat.Charges
