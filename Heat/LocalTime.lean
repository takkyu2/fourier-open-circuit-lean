module

public import Heat.Parallel

/-! Extension of a short-time action by the group law; both signs of real time. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Clock

def run {G : Type*} [Group G] (p : ℝ → G) (t : ℝ) : G :=
  p (tail t) * p step ^ block t

theorem step_pos : 0 < step := by norm_num [step]

theorem tail_range (t : ℝ) : tail t ∈ Set.Ico 0 step := by
  unfold tail block step
  constructor <;> linarith [Int.floor_le (8*t),Int.lt_floor_add_one (8*t)]

theorem representation (t : ℝ) (n : ℤ) (r : ℝ) (he : t = r + n * step)
    (hr : r ∈ Set.Ico 0 step) : block t = n ∧ tail t = r := by
  have b : block t = n := by
    rw [block,Int.floor_eq_iff]
    unfold step at he hr
    constructor <;> linarith [hr.1,hr.2]
  exact ⟨b,by rw [tail,b,he]; ring⟩

variable {G : Type*} [Group G] {p : ℝ → G}

def Short (p : ℝ → G) : Prop :=
  ∀ u v, 0 ≤ u → 0 ≤ v → u+v ≤ step → p (u+v) = p u * p v

theorem Short.zero (h : Short p) : p 0 = 1 := by
  have e := h 0 0 le_rfl le_rfl (by linarith [step_pos])
  rw [zero_add] at e
  exact mul_left_cancel ((mul_one (p 0)).trans e).symm

theorem Short.advance (h : Short p) (t : ℝ) {u : ℝ} (hu : u ∈ Set.Icc 0 step) :
    run p (t+u) = p u * run p t := by
  obtain ⟨a,b⟩ := tail_range t
  by_cases q : u + tail t < step
  · obtain ⟨n,r⟩ := representation (t+u) (block t) (u+tail t)
      (by unfold tail; ring) ⟨add_nonneg hu.1 a,q⟩
    rw [run,n,r,h u _ hu.1 a q.le,run,mul_assoc]
  · have hq := le_of_not_gt q
    obtain ⟨n,r⟩ := representation (t+u) (block t + 1) (u+tail t-step)
      (by push_cast; unfold tail; ring) ⟨by linarith,by linarith [hu.2]⟩
    have e := h (u+tail t-step) (step-tail t) (by linarith) (by linarith) (by linarith [hu.2])
    rw [show u+tail t-step+(step-tail t)=u by ring] at e
    have f := h (step-tail t) (tail t) (by linarith) a (by linarith)
    rw [sub_add_cancel] at f
    rw [run,n,r,zpow_add, zpow_one,run, e]
    rw [← mul_assoc,← mul_assoc, mul_assoc _ (p (step-tail t)),← f]
    rw [mul_assoc,mul_assoc]
    exact congrArg (fun a => p (u+tail t-step) * a) (Commute.self_zpow _ _).eq.symm

theorem Short.shift (h : Short p) (t : ℝ) (n : ℤ) :
    run p (t + n * step) = p step ^ n * run p t := by
  have h1 (s : ℝ) := h.advance s (u := step) ⟨step_pos.le,le_rfl⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one,add_mul,one_mul,← add_assoc,h1,ih,
      add_comm (i : ℤ) 1,zpow_add,zpow_one,mul_assoc]
  | pred i ih =>
    apply mul_left_cancel (a := p step)
    rw [← h1]
    rw [show t + ((↑(-↑i - 1 : ℤ) : ℝ)) * step + step = t + ((↑(-↑i : ℤ) : ℝ)) * step
      by push_cast; ring,ih,← mul_assoc]
    nth_rw 2 [← zpow_one (p step)]
    rw [← zpow_add,show (1 : ℤ) + (-↑i - 1) = -↑i by omega]

theorem Short.add (h : Short p) (t u : ℝ) : run p (t+u) = run p u * run p t := by
  have ht := tail_range u
  have eq : t+u = t + block u * step + tail u := by unfold tail; ring
  rw [eq, h.advance _ (u := tail u) ⟨ht.1,ht.2.le⟩, h.shift,← mul_assoc]
  rfl

theorem Short.run_zero (h : Short p) : run p 0 = 1 := by
  simp [run,tail,block,h.zero]

theorem Short.run_small (h : Short p) {u : ℝ} (hu : u ∈ Set.Icc 0 step) :
    run p u = p u := by
  simpa [h.run_zero] using h.advance 0 hu

theorem Short.neg (h : Short p) (u : ℝ) : run p (-u) = (run p u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.add, add_neg_cancel,h.run_zero]

theorem generate (P : ℝ → Prop)
    (hs : ∀ t ∈ Set.Icc 0 step, P t) (hm : P (-step))
    (hp : ∀ u v, P u → P v → P (u+v)) (t : ℝ) : P t := by
  have hi (n : ℤ) : P (n * step) := by
    induction n using Int.induction_on with
    | zero => simpa using hs 0 ⟨le_rfl,step_pos.le⟩
    | succ i ih =>
      rw [Int.cast_add,Int.cast_one,add_mul,one_mul]
      exact hp _ _ ih (hs _ ⟨step_pos.le,le_rfl⟩)
    | pred i ih =>
      rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,sub_eq_add_neg]
      exact hp _ _ ih hm
  have e : t = block t * step + tail t := by unfold tail; ring
  obtain ⟨a,b⟩ := tail_range t
  exact e.symm ▸ hp _ _ (hi (block t)) (hs _ ⟨a,b.le⟩)

theorem generate_pos (P : ℝ → Prop)
    (hs : ∀ t ∈ Set.Icc 0 step, P t)
    (hp : ∀ u v, 0 ≤ u → 0 ≤ v → P u → P v → P (u+v))
    (t : ℝ) (ht : 0 ≤ t) : P t := by
  have hi (n : ℕ) : P (n * step) := by
    induction n with
    | zero => simpa using hs 0 ⟨le_rfl,step_pos.le⟩
    | succ i ih =>
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact hp _ _ (mul_nonneg (by positivity) step_pos.le) step_pos.le ih (hs _ ⟨step_pos.le,le_rfl⟩)
  have hb : 0 ≤ block t := Int.floor_nonneg.mpr (by positivity)
  have e : t = (block t).toNat * step + tail t := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hb]; unfold tail; ring
  obtain ⟨a,b⟩ := tail_range t
  rw [e]
  exact hp _ _ (mul_nonneg (by positivity) step_pos.le) a (hi _) (hs _ ⟨a,b.le⟩)

end PureHeat.Clock
