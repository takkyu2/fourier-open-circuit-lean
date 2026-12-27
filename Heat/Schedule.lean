module

public import Heat.LocalTime
public import Heat.Ensemble

/-! Autonomous propagation in lifted angle coordinates. Each return of
a clock triggers exactly the same canonical identification. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Clock

open Gate Wiring Classical
variable {X E : Type*} {w : Wiring X E} {a : E → ℝ} {u v t : ℝ}

theorem hit_add (a : E → ℝ) (t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    hit a t (u+v) = hit a t u ∪ hit a (t+u) v := by
  ext e
  simp only [hit,Set.mem_ofPred_eq,Set.mem_Ioc, Set.mem_union]
  constructor
  · rintro ⟨m,b,c⟩
    by_cases h : a e + m ≤ t + u
    · exact Or.inl ⟨m,b,h⟩
    · exact Or.inr ⟨m,lt_of_not_ge h,by linarith⟩
  · rintro (⟨m,h,h'⟩|⟨m,h,h'⟩) <;> exact ⟨m,by linarith,by linarith⟩

theorem together {u v x y : ℝ} (h : u ≤ step) (hx : x ∈ Set.Ioc v (v+u))
    (hy : y ∈ Set.Ioc v (v+u)) : |x-y| ≤ step := by
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem Spaced.matching (hs : Spaced w a) (t : ℝ) (hu : u ≤ step) :
    w.Matching (hit a t u) := by
  constructor
  · rintro e ⟨m,hm⟩ f ⟨n,hn⟩ he
    exact (hs _ _ (Or.inl he) m n (together hu hm hn)).1
  · rintro e ⟨m,hm⟩ f ⟨n,hn⟩ he
    exact (hs _ _ (Or.inr he) m n (together hu hm hn)).1

theorem Spaced.separated (hs : Spaced w a) (t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u+v ≤ step) : Disjoint (hit a t u) (hit a (t+u) v) := by
  apply Set.disjoint_left.mpr
  rintro e ⟨m,hm⟩ ⟨n,hn⟩
  have hi : a e + m ∈ Set.Ioc t (t+(u+v)) := ⟨hm.1,by linarith [hm.2]⟩
  have hj : a e + n ∈ Set.Ioc t (t+(u+v)) := ⟨by linarith [hn.1],by linarith [hn.2]⟩
  have en := (hs e e (.inl rfl) m n (together h hi hj)).2
  subst n
  exact hn.1.not_ge hm.2

def Spaced.pulse (hs : Spaced w a) (u : ℝ) : Equiv.Perm (World X E) :=
  if h : u ≤ step then
    { toFun := next w a u
      invFun := prev w a u
      left_inv := by
        intro z
        simp only [next,prev,add_sub_cancel_right]
        exact Prod.ext rfl ((hs.matching z.1 h).inverse (F := scatter) (B := backward) undo z.2)
      right_inv := by
        intro z
        simp only [next,prev,sub_add_cancel]
        exact Prod.ext rfl ((hs.matching (z.1-u) h).inverse (F := backward) (B := scatter) redo z.2) }
  else 1

theorem Spaced.advance (hs : Spaced w a) (hu : u ≤ step) :
    ⇑(hs.pulse u) = next w a u := by rw [pulse,dite_eq_left hu]; rfl

theorem Spaced.retreat (hs : Spaced w a) (hu : u ≤ step) :
    ⇑(hs.pulse u)⁻¹ = prev w a u := by rw [pulse,dite_eq_left hu]; rfl

theorem Spaced.short (hs : Spaced w a) : Short hs.pulse := by
  intro u v hu hv h
  apply Equiv.ext
  rintro ⟨s,z⟩
  rw [Equiv.Perm.mul_apply,hs.advance h,hs.advance (show u ≤ step by linarith),
    hs.advance (show v ≤ step by linarith)]
  have l := hs.matching s h
  rw [add_comm u v,hit_add a s hv hu] at l
  simp only [next,add_comm u v,hit_add a s hv hu,add_assoc,
    l.combine (hs.separated s hv hu (by linarith))]

theorem Spaced.flow_run (hs : Spaced w a) (v : ℝ) (z : World X E) :
    flow w a v z = run hs.pulse v z := by
  rw [run,Equiv.Perm.mul_apply,hs.advance (tail_range v).2.le]
  unfold flow
  dsimp only
  cases hb : block v with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,
      Int.natAbs_natCast, not_lt.mpr (Int.natCast_nonneg _),ite_false,zpow_natCast,
      Equiv.Perm.coe_pow,hs.advance (le_refl step)]
  | negSucc n =>
    simp only [Int.negSucc_lt_zero,ite_true,zpow_negSucc,← inv_pow,Equiv.Perm.coe_pow,
      hs.retreat (le_refl step)]
    rfl

theorem Spaced.small (hs : Spaced w a) (h : u ∈ Set.Icc 0 step) (z : World X E) :
    flow w a u z = next w a u z := by
  rw [hs.flow_run,hs.short.run_small h,hs.advance h.2]

theorem Spaced.minus (hs : Spaced w a) (h : u ∈ Set.Icc 0 step) (z : World X E) :
    flow w a (-u) z = prev w a u z := by
  rw [hs.flow_run,hs.short.neg,hs.short.run_small h,hs.retreat h.2]

theorem Spaced.zero (hs : Spaced w a) (z : World X E) : flow w a 0 z = z := by
  rw [hs.flow_run,hs.short.run_zero]; rfl

theorem Spaced.add (hs : Spaced w a) (u v : ℝ) (z : World X E) :
    flow w a (u+v) z = flow w a v (flow w a u z) := by
  rw [hs.flow_run,hs.short.add,hs.flow_run,hs.flow_run]; rfl

theorem Spaced.time (hs : Spaced w a) (v : ℝ) (z : World X E) :
    (flow w a v z).1 = z.1 + v := by
  revert z
  refine generate (fun u => ∀ z, (flow w a u z).1 = z.1 + u) ?_ ?_ ?_ v
  · intro u hu z; rw [hs.small hu]; rfl
  · intro z; rw [hs.minus ⟨step_pos.le,le_rfl⟩,← sub_eq_add_neg]; rfl
  · intro t u ht hu z; rw [hs.add,hu,ht,add_assoc]

theorem Spaced.safe (hs : Spaced w a) (v : ℝ) (z : World X E) (h : PureHeat.safe z.2) :
    PureHeat.safe (flow w a v z).2 := by
  revert z
  refine generate (fun u => ∀ z, PureHeat.safe z.2 → PureHeat.safe (flow w a u z).2) ?_ ?_ ?_ v
  · intro u hu z h; rw [hs.small hu]; exact h.forward (hs.matching _ hu.2)
  · intro z h; rw [hs.minus ⟨step_pos.le,le_rfl⟩]; exact h.reverse (hs.matching _ le_rfl)
  · intro t u ht hu z h; rw [hs.add]; exact hu _ (ht z h)

theorem Spaced.sections (hs : Spaced w a) (t u v : ℝ) (s : Config X E) :
    sectionAt w a t (u+v) s = sectionAt w a (t+u) v (sectionAt w a t u s) := by
  have ht : (flow w a u (t,s)).1 = t+u := hs.time u (t,s)
  unfold sectionAt
  rw [hs.add,← ht,Prod.mk.eta]

theorem Spaced.meas (hs : Spaced w a) (t u : ℝ) :
    Measurable (sectionAt w a t u) := by
  revert t
  refine generate (fun u => ∀ t, Measurable (sectionAt w a t u)) ?_ ?_ ?_ u
  · intro v hv t
    unfold sectionAt
    simp only [hs.small hv,next]
    exact w.measurable_update _ measurable_scatter
  · intro t
    unfold sectionAt
    simp only [hs.minus ⟨step_pos.le,le_rfl⟩,prev]
    exact w.measurable_update _ equiv.measurable_invFun
  · intro u v hu hv t
    have he : sectionAt w a t (u+v) = sectionAt w a (t+u) v ∘ sectionAt w a t u :=
      funext (hs.sections _ _ _)
    rw [he]
    exact (hv _).comp (hu _)

end PureHeat.Clock
