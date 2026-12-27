module

public import Heat.Entrance

/-! Physical observations for arbitrary initial phases and pulse fractions. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


open Stats Clock Circuit Band Gibbs Classical
variable {X : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ} {t u R : ℝ}
  {z : PhaseSpace X d} {i : Port X}

/-- Use the equilibrium section a half pulse before zero as integration coordinates. -/
def arrive (b : Moves X d) (a : X → ℝ) (t : ℝ) := mesh b a (-eps) t
def seen (b : Moves X d) (a : X → ℝ) (t : ℝ) (i : Port X) (z : PhaseSpace X d) :=
  component b a i.1 i.2 t (arrive b a t z)
def heatAt (b : Moves X d) (a : X → ℝ) (t : ℝ) (x : X) (z : PhaseSpace X d) :=
  cell b a x t (arrive b a t z)

theorem arriving (hd : dimensions d) (ha : short b a) (t u : ℝ) (z : PhaseSpace X d) :
    mesh b a t u (arrive b a t z) = arrive b a u z :=
  (ha.spacing hd).via _ _ _ _

theorem entrance (hd : dimensions d) (ha : short b a) :
    arrive b a (-eps) = id := funext ((ha.spacing hd).route_self _)

theorem departure (hd : dimensions d) (ha : short b a) :
    arrive b a eps = post (wiring b) (inside a d 0) := by
  unfold arrive mesh post inside
  simpa using (ha.spacing hd).run
    (show 0-eps ≤ 0+eps by linarith [eps_pos]) (eps_step 0)

theorem seen_mix (hd : dimensions d) (ha : short b a) (t : ℝ) (i : Port X) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ z : PhaseSpace X d, seen b a t i z =
      (1-r) * value i (arrive b a (t-eps) z) + r * value i (arrive b a (t+eps) z) := by
  obtain ⟨r,hr,f⟩ := interpolate hd ha i.1 i.2 t
  refine ⟨r,hr,fun z => ?_⟩
  rw [seen,f,front,back,arriving hd ha,arriving hd ha,value_port,value_port]

theorem original (hd : dimensions d) (ha : short b a) :
    Blend (wiring b) (inside a d 0) (seen b a 0) := by
  have hm : (wiring b).Matching (inside a d 0) := (ha.spacing hd).active_matching (eps_step 0)
  refine ⟨hm,fun i => ?_,fun e he z => ?_⟩
  · simpa only [zero_add,zero_sub,entrance hd ha,departure hd ha,id_eq] using seen_mix hd ha 0 i
  · have g (p : Bool) : seen b a 0 (node (wiring b) e p) z =
        (1-part a 0 e)*value (node (wiring b) e p) z +
        part a 0 e*value (node (wiring b) e p) (post (wiring b) (inside a d 0) z) := by
      rw [seen,node_eq]
      simp only [value_port]
      simpa only [front,back,arriving hd ha,zero_add,zero_sub,entrance hd ha,
        departure hd ha,id_eq] using (side_band hd ha he p (arrive b a 0 z)).1
    have l := g false
    have r := g true
    change seen b a 0 (A _ _) z = (1-part a 0 e)*value (A _ _) z +
      part a 0 e*value (A _ _) (post _ (inside a d 0) z) at l
    simp only [node,ite_true] at r
    rw [l,r,add_add_add_comm,← mul_add,← mul_add,post_total hm he]
    ring

variable [Fintype X]

def conditional (U : ℝ) (T : X → ℝ) (b : Moves X d) (a : X → ℝ) :=
  localLaw U T (seen b a 0)

variable {U m : ℝ} {T : X → ℝ}

theorem conditional_prob (hd : dimensions d) (ha : short b a) (g : Range T m U) :
    IsProbabilityMeasure (conditional U T b a) :=
  local_prob (original hd ha) g

theorem starting (hd : dimensions d) (ha : short b a) (g : Range T m U) :
    Estimate (conditional U T b a) (arrive b a eps) (fun _ => 0) (cap m U) (budget m U) 0 := by
  rw [departure hd ha]
  exact launch (original hd ha) g


theorem from_start (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : eps ≤ t) :
    Estimate (conditional U T b a) (arrive b a t) (fun _ => 0) (cap m U) (budget m U) 0 := by
  have := conditional_prob hd ha g
  have e := (starting hd ha g).advance (ha.spacing hd) ht
  have f : (fun z => mesh b a eps t (arrive b a eps z)) = arrive b a t :=
    funext (arriving hd ha eps t)
  rw [← f]
  exact e

def CutTime (t : ℝ) := t = -eps ∨ eps ≤ t

theorem cut_L2 (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : CutTime t)
    (i : Port X) :
    MemLp (fun z => value i (arrive b a t z)) 2 (conditional U T b a) := by
  rcases ht with rfl|h
  · rw [entrance hd ha];exact pre_L2 (original hd ha) g i
  · exact (from_start hd ha g h).lp i

theorem cut_var (hd : dimensions d) (ha : short b a) (g : Range T m U) (ht : CutTime t)
    (c : Coeff X) :
    var (conditional U T b a) (fun z => point c (arrive b a t z)) ≤ budget m U * size c := by
  rcases ht with rfl|h
  · rw [entrance hd ha];exact pre_var (original hd ha) g c
  · exact (from_start hd ha g h).coeff c

def ReadTime (t : ℝ) := t = 0 ∨ 2*eps ≤ t

theorem ReadTime.left (h : ReadTime t) : CutTime (t-eps) := by
  unfold CutTime;rcases h with rfl|p
  · simp
  · right;linarith

theorem ReadTime.right (h : ReadTime t) : CutTime (t+eps) := by
  unfold CutTime;right;rcases h with rfl|p <;> linarith [eps_pos]

end PureHeat.Lattice
