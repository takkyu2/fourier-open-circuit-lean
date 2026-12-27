module

public import Heat.Readout

/-! Equilibrium resampling of an inactive port or one complete scatter input. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Gibbs


open Stats Circuit Gate Product Classical Function
variable {X E : Type*} {w : Wiring X E} {S : Set E} {U : ℝ}
    {e f : E} {i j : Port X}

def singlePort (i : Port X) (u : Config X E × Config X E) : Config X E :=
  if i.1 then ((u.2.1.1,update u.2.1.2 i.2 (u.1.1.2 i.2)),u.2.2)
  else ((update u.2.1.1 i.2 (u.1.1.1 i.2),u.2.1.2),u.2.2)

def pairPort (w : Wiring X E) (e : E) (u : Config X E × Config X E) : Config X E :=
  plug w e u.2 (w.get u.1 e)

theorem single_mp (hu : 0 < U) (i : Port X) :
    MeasurePreserving (singlePort i) ((eqLaw X E U).prod (eqLaw X E U)) (eqLaw X E U) := by
  let μ := Measure.infinitePi (fun _ : X => law U)
  let ν := (stream E).prod (stream E)
  have := prob hu
  have : IsProbabilityMeasure μ := by unfold μ;infer_instance
  have : IsProbabilityMeasure ν := by unfold ν;infer_instance
  have z (j : X) : MeasurePreserving (fun p : (X → ℝ) × (X → ℝ) => update p.2 j (p.1 j))
      (μ.prod μ) μ :=
    (resample_preserving (fun _ => law U) j).comp
      ((measurePreserving_eval_infinitePi (fun _ => law U) j).prod (MeasurePreserving.id μ))
  have a : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have b : MeasurePreserving Prod.snd (ν.prod ν) ν := measurePreserving_snd
  rcases i with ⟨p,j⟩
  cases p
  · exact combine (combine (z j) a) b
  · exact combine (combine a (z j)) b

theorem pair_mp (hu : 0 < U) (w : Wiring X E) (e : E) :
    MeasurePreserving (pairPort w e) ((eqLaw X E U).prod (eqLaw X E U)) (eqLaw X E U) := by
  have := prob_eq X E hu
  have := joint_prob hu
  exact (plug_preserving w e hu).comp ((edge_eval w e hu).prod (MeasurePreserving.id _))

def dual (w : Wiring X E) (e : E) : Finset (Port X) := {A w e,B w e}
def post (w : Wiring X E) (S : Set E) := w.update S scatter

@[fun_prop] theorem post_meas (w : Wiring X E) (S : Set E) : Measurable (post w S) :=
  w.measurable_update _ measurable_scatter

theorem node_dual (w : Wiring X E) (e : E) (p : Bool) : node w e p ∈ dual w e := by
  cases p <;> simp [dual,node]

theorem dual_node (h : i ∈ dual w e) : ∃ p, i = node w e p := by
  simp only [dual,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩


theorem idle_not (hi : idle w S i) (he : e ∈ S) : i ∉ dual w e := by
  intro g
  obtain ⟨p,hp⟩ := dual_node g
  exact hi e he p hp.symm

theorem node_unique (hm : w.Matching S) (he : e ∈ S) (hf : f ∈ S)
    (hi : i ∈ dual w e) (hj : i ∈ dual w f) : e = f := by
  obtain ⟨p,rfl⟩ := dual_node hi
  obtain ⟨r,h⟩ := dual_node hj
  cases p <;> cases r <;> simp [node,A,B] at h
  · exact hm.1 he hf h
  · exact hm.2 he hf h

theorem single_val (x y : Config X E) :
    value i (singlePort i (x,y)) = value i x := by
  rcases i with ⟨p,i⟩;cases p <;> simp [singlePort,value,pick]

theorem single_off (h : j ≠ i) (x y : Config X E) :
    value j (singlePort i (x,y)) = value j y := by
  rcases i with ⟨p,i⟩;rcases j with ⟨r,j⟩
  cases p <;> cases r <;> simp [singlePort,value,pick] at * <;> simp_all

theorem pair_val (hi : i ∈ dual w e) (x y : Config X E) :
    value i (pairPort w e (x,y)) = value i x := by
  obtain ⟨p,rfl⟩ := dual_node hi
  cases p <;> simp [value,node,pick,pairPort,plug,install,A,B,Wiring.get]

theorem pair_off (hi : i ∉ dual w e) (x y : Config X E) :
    value i (pairPort w e (x,y)) = value i y := by
  rcases i with ⟨p,i⟩
  cases p <;> simp [dual,A,B] at hi <;> simp [value,pick,pairPort,plug,install,hi]

theorem single_get (hi : idle w S i) (he : e ∈ S) (x y : Config X E) :
    w.get (singlePort i (x,y)) e = w.get y e := by
  have n := idle_not hi he
  have a : A w e ≠ i := fun h => n (by rw [← h];exact node_dual w e false)
  have b : B w e ≠ i := fun h => n (by rw [← h];exact node_dual w e true)
  exact Prod.ext (Prod.ext (single_off a x y) (single_off b x y)) (by unfold singlePort;split <;> rfl)


theorem post_eq (hm : w.Matching S) (he : e ∈ S) (hi : i ∈ dual w e)
    {x y : Config X E} (h : w.get x e = w.get y e) :
    value i (post w S x) = value i (post w S y) := by
  have k : w.get (post w S x) e = w.get (post w S y) e := by
    unfold post
    rw [hm.get_update x scatter he,hm.get_update y scatter he,h]
  obtain ⟨p,rfl⟩ := dual_node hi
  cases p
  · exact congrArg (fun z => z.1.1) k
  · exact congrArg (fun z => z.1.2) k

structure Copies (w : Wiring X E) (S : Set E) (s : Finset (Port X))
    (J : Config X E × Config X E → Config X E) : Prop where
  preIn : ∀ i ∈ s, ∀ x y, value i (J (x,y)) = value i x
  preOut : ∀ i ∉ s, ∀ x y, value i (J (x,y)) = value i y
  postIn : ∀ i ∈ s, ∀ x y, value i (post w S (J (x,y))) = value i (post w S x)
  postOut : ∀ i ∉ s, ∀ x y, value i (post w S (J (x,y))) = value i (post w S y)

theorem copy_single (hm : w.Matching S) (hi : idle w S i) :
    Copies w S {i} (singlePort i) := by
  constructor
  · intro j hj;rw [mem_singleton.mp hj];exact single_val
  · intro j hj;exact single_off (mt mem_singleton.mpr hj)
  · intro j hj x y;rw [mem_singleton.mp hj]
    simp only [post,idle_value hi,single_val]
  · intro j hj x y
    by_cases hj' : idle w S j
    · simp only [post,idle_value hj',single_off (mt mem_singleton.mpr hj)]
    unfold idle at hj';push Not at hj'
    obtain ⟨f,hf,p,rfl⟩ := hj'
    exact post_eq hm hf (node_dual w f p) (single_get hi hf x y)

theorem copy_pair (hm : w.Matching S) (he : e ∈ S) :
    Copies w S (dual w e) (pairPort w e) := by
  refine ⟨fun _ hi => pair_val hi,fun _ hi => pair_off hi,?_,?_⟩
  · intro i hi x y
    exact post_eq hm he hi (get_plug w e y (w.get x e))
  · intro j hj x y
    by_cases hj' : idle w S j
    · simp only [post,idle_value hj',pair_off hj]
    unfold idle at hj';push Not at hj'
    obtain ⟨f,hf,p,rfl⟩ := hj'
    have g : e ≠ f := by rintro rfl; exact hj (node_dual ..)
    exact post_eq hm hf (node_dual w f p) (Band.get_other hm he hf g y (w.get x e))

end PureHeat.Gibbs
