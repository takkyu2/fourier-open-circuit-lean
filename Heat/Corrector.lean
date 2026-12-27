module

public import Heat.Layer

/-! A bounded corrector for all short heights, including asynchronous, nonperiodic cuts. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice

open Clock Circuit Classical

variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u : ℝ}

/- `Lattice.drive` is defined in Heat.Specification.
Only the directed, intercell Z's contribute to the transported energy. -/

def signDrive (h : Fin d → ℝ) (e : Links X d) := if e.2.2 then -h e.2.1 else h e.2.1

theorem normSq_pos (h : Fin d → ℝ) : 0 ≤ normSq h := sum_nonneg fun _ _ => sq_nonneg _

def weight (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (side : Bool) (t : ℝ) (i : X) : ℝ :=
  ∑ j, if lit b a side i j t then h j / 2 else 0

theorem weight_off (h : Fin d → ℝ) (h₁ : t ≤ u) {side : Bool} {i : X}
    (he : ¬Wiring.onPort (endAt b side) (active (phase d a) t u) i) :
    weight b a h side u i = weight b a h side t i := by
  simp only [weight,lit_off h₁ he]

theorem short.weight_at (hd : dimensions d) (ha : short b a) (h : Fin d → ℝ)
    (h₁ : u ≤ t+step) {e : Links X d} (he : e ∈ active (phase d a) t u) (side : Bool) :
    weight b a h side t (endAt b side e) = (if e.2.2 then h e.2.1 / 2 else 0) ∧
    weight b a h side u (endAt b side e) = (if e.2.2 then 0 else h e.2.1 / 2) := by
  obtain ⟨m,hm⟩ := he
  have g : atPort b a side (endAt b side e) e.2.1 e.2.2 m ∈ Set.Ioc t u := by
    rw [atPort,wire_end]; exact hm
  have L := ha.lit_at hd h₁ g
  unfold weight
  constructor
  · simp only [fun l => (L l).1,ite_and]
    simp
  · simp only [fun l => (L l).2,ite_and]
    cases q : e.2.2 <;> simp

theorem weight_sq (hd : dimensions d) (a : X → ℝ) (b : Moves X d) (h : Fin d → ℝ)
    (side : Bool) (t : ℝ) (i : X) : weight b a h side t i ^ 2 ≤ normSq h / 2 := by
  let f := fun j => if lit b a side i j t then h j / 2 else 0
  have e : (∑ j, f j)^2 ≤ (d:ℝ) * ∑ j, f j ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f
  have k : (∑ j, f j ^ 2) ≤ normSq h / 4 := by
    rw [normSq,sum_div]
    refine sum_le_sum fun j _ => ?_
    unfold f
    split
    · exact le_of_eq (by ring)
    · simp; positivity
  have le : (d:ℝ) ≤ 2 := by rcases hd with rfl|rfl <;> norm_num
  refine e.trans ((mul_le_mul le k (by positivity) (by norm_num)).trans ?_)
  exact le_of_eq (by ring)

variable [Fintype X]

def psi (T : ℝ) (b : Moves X d) (a : X → ℝ) (h : Fin d → ℝ) (t : ℝ) :
    PhaseSpace X d → ℝ :=
  corrector T (weight b a h false) (fun t i => -weight b a h true t i) t

theorem corrector_identity (hd : dimensions d) (ha : short b a) (T : ℝ) (h : Fin d → ℝ)
    (ht : t ≤ u) (s : PhaseSpace X d) :
    impulse (wiring b) (phase d a) (drive h) t u s +
    (psi T b a h u (route (wiring b) (phase d a) t u s) - psi T b a h t s) =
    innovations (wiring b) (phase d a) (signDrive h) t u s := by
  apply telescope (ha.spacing hd) T (weight b a h false) (fun t i => -weight b a h true t i)
    (drive h) (signDrive h) _ _ _ ht s
  · exact fun _ _ ht _ _ he => weight_off (side := false) (b := b) h ht he
  · exact fun _ _ ht _ _ he => congrArg Neg.neg (weight_off (side := true) (b := b) h ht he)
  · intro r v hr hv e he q
    have A := ha.weight_at hd h hv he false
    have B := ha.weight_at hd h hv he true
    simp only [endAt,Bool.false_eq_true,ite_false,ite_true] at A B
    rw [A.1,A.2,B.1,B.2]
    cases ek : e.2.2 <;> simp [drive,signDrive,ek,inc,delta,xi] <;>
      linarith [congrArg (fun z => h e.2.1 * z) (Gate.total q)]

theorem sum_drive (X : Type*) [Fintype X] (h : Fin d → ℝ) :
    (∑ e : Links X d, drive h e ^2) = Fintype.card X * normSq h := by
  simp [Fintype.sum_prod_type,drive,normSq]

theorem sum_sign (X : Type*) [Fintype X] (h : Fin d → ℝ) :
    (∑ e : Links X d, signDrive h e ^2) = 2*Fintype.card X * normSq h := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool,signDrive,ite_true,Bool.false_eq_true,
    ite_false,neg_sq,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,normSq]
  ring

def scale (X : Type*) [Fintype X] (T : ℝ) (h : Fin d → ℝ) : ℝ :=
  Fintype.card X * T^2 * normSq h

theorem scale_nonneg (X : Type*) [Fintype X] (T : ℝ) (h : Fin d → ℝ) :
    0 ≤ scale X T h := mul_nonneg (by positivity) (normSq_pos _)

theorem psi_ms (hd : dimensions d) (b : Moves X d) (a : X → ℝ) {T : ℝ} (ht : 0 < T)
    (h : Fin d → ℝ) (t : ℝ) : ms (eqLaw X (Links X d) T) (psi T b a h t) ≤ scale X T h := by
  unfold psi corrector
  rw [linear_ms ht]
  calc
    _ ≤ T^2 * ∑ _ : X, normSq h := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
      rw [neg_sq]
      linarith [weight_sq hd a b h true t i,weight_sq hd a b h false t i]
    _ = _ := by simp [scale]; ring

theorem noise_slope (hd : dimensions d) (ha : short b a) {T : ℝ} (ht : 0 < T)
    (h : Fin d → ℝ) (h₁ : t ≤ u) :
    |ms (eqLaw X (Links X d) T) (innovations (wiring b) (phase d a) (signDrive h) t u)
      - (u-t) * scale X T h| ≤ scale X T h := by
  rw [(innovations_ms ht (ha.spacing hd) _ h₁).2]
  have e := cost_error T (phase d a) (signDrive h) h₁
  rw [sum_sign,show 2 * Fintype.card X * normSq h * (T^2/2) = scale X T h by unfold scale; ring] at e
  exact e

end PureHeat.Lattice
