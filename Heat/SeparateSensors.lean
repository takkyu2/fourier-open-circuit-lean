module

public import Heat.TermValues

/-! All five kinds of coordinate projection occur in the algebra. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {F G : C(Reading J, ℝ)}

def sensorFn (k : Sensor J) : C(Reading J, ℝ) :=
  ⟨fun x => x k,continuous_subtype_val.comp (continuous_apply _)⟩

def clockFn : SampleFn ℝ :=
  ⟨fun x => PL.Probe.clip (x/2),by unfold PL.Probe.clip; fun_prop,
    fun _ => PL.Probe.clip_bd _⟩

def markFn (j : Fin (2*d+1)) : SampleFn (Mark d) :=
  ⟨fun x => PL.Probe.clip (x j),by unfold PL.Probe.clip; fun_prop,
    fun _ => PL.Probe.clip_bd _⟩

def seedFn : TapeFn where
  ev := PL.Probe.clip
  meas := by unfold PL.Probe.clip; fun_prop
  bd := PL.Probe.clip_bd
  slope := 1
  nn := zero_le_one
  diff x y := by rw [one_mul]; exact PL.Probe.clip_near _ _

def phaseTerm (d : ℕ) : Term d := {Term.baseTerm d with clock := clockFn}

def edgeTerm (v : Sites d) (j : Fin d) : Term d :=
  {Term.baseTerm d with grad := byEdge v j, small := fun _ => PL.Probe.clip_bd _}

def markTerm (v : Sites d) (j : Fin (2*d+1)) : Term d :=
  {Term.baseTerm d with label := fun w =>
    if w = v then markFn j else SampleFn.trivial _}

def portTerm (a : Idx d) : Term d :=
  {Term.baseTerm d with
    rate := fun b => if b = a then 1 else 0
    nn := fun _ => by split <;> norm_num}

def seedTerm (a : Tape d) : Term d :=
  {Term.baseTerm d with internal := fun b => if b = a then seedFn else skip}

theorem mono_sensor (k : Sensor J) : Monomial (sensorFn k) := by
  rcases k with (a | (⟨v,j⟩ | (⟨v,j⟩ | (a | b))))
  · refine ⟨phaseTerm d,fun l i x _ => ?_⟩
    simp [phaseTerm,clockFn,cellRead,sensorFn,view,fenced,Term.sample,Term.term,Term.env,Term.ambient,Term.letters,
      Term.baseTerm,SampleFn.trivial,skip,unitGrad,PL.LocalGradient.factor,rooted,script,jot,lap,wave]
  · refine ⟨edgeTerm v.1 j,fun l i x _ => ?_⟩
    simp [edgeTerm,byEdge,cellRead,sensorFn,view,fenced,Term.sample,Term.term,Term.env,Term.ambient,Term.letters,
      Term.baseTerm,SampleFn.trivial,skip,PL.LocalGradient.factor,rooted,script,jot,lap,wave]
  · refine ⟨markTerm v.1 j,fun l i x _ => ?_⟩
    simp [markTerm,cellRead,sensorFn,view,fenced,Term.sample,Term.term,Term.env,Term.ambient,Term.letters,
      Term.baseTerm,SampleFn.trivial,skip,unitGrad,PL.LocalGradient.factor,rooted,script,jot,lap,wave]
    rw [prod_eq_single_of_mem v.1 v.2]
    · simp [markFn]
    · intro w _ h; simp [h]
  · refine ⟨portTerm a.1,fun l i x hx => ?_⟩
    simp [portTerm,cellRead,sensorFn,view,fenced,Term.sample,Term.term,Term.env,Term.ambient,Term.letters,
      Term.baseTerm,SampleFn.trivial,skip,unitGrad,PL.LocalGradient.factor,rooted,script,jot,lap,wave]
    rw [prod_eq_single_of_mem a.1 a.2]
    · have z := pos_at (loc a.1 l i) hx
      simp [PL.Probe.clip,min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr z.le)),
        max_eq_right ((by norm_num : (-1:ℝ) ≤ 0).trans (Real.exp_pos _).le)]
    · intro w _ h; simp [h]
  · refine ⟨seedTerm b.1,fun l i x _ => ?_⟩
    simp [seedTerm,cellRead,sensorFn,view,fenced,Term.sample,Term.term,Term.env,Term.ambient,Term.letters,
      Term.baseTerm,SampleFn.trivial,skip,unitGrad,PL.LocalGradient.factor,rooted,script,jot,lap,wave]
    rw [prod_eq_single_of_mem b.1 b.2]
    · simp [seedFn,reread]
    · intro w _ h; simp [h]

end PureHeat.Charges
