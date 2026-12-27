module

public import Heat.SeparableTerm

/-! Multiplication of section readings is pointwise on the regular chart. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

variable {F G : C(Reading J, ℝ)}

variable {P : Finset (Idx d)} {U : Finset (Tape d)}

def reread (u : Tape d) (i : SitesOf l) (x : Gas l) :=
  seed u.1 (line u.2 l i) x

namespace Term

def ambient (p : Term d) : Weights d :=
  fun l i z => p.clock.ev (tickMod (z.1.1 i)) * rooted p.grad l i z

def env (p : Term d) (J : Finset (Sites d)) : Weights d :=
  fun l i z => p.ambient l i z *
    ∏ v ∈ J, (p.label v).ev (z.2 (PL.recenter l i v))

def letters (p : Term d) : Alphabet d := fun a => lap (p.nn a)

def term (p : Term d) (J : Finset (Sites d)) (P : Finset (Idx d))
    (U : Finset (Tape d)) : Panel d :=
  fun l i x => script (p.env J) P p.letters l i x *
    ∏ u ∈ U, (p.internal u).ev (reread u i x.2)

def sample (p : Term d) (J : Finset (Sites d)) : Panel d :=
  p.term J (ports J) (slots J)

theorem times_sample (p q : Term d) (J : Finset (Sites d)) (i : SitesOf l)
    (x : Box l) :
    (p.times q).sample J l i x = p.sample J l i x * q.sample J l i x := by
  simp only [sample,term,env,ambient,rooted,PL.LocalGradient.factor,letters,script,jot,
    times,SampleFn.times,TapeFn.times,gradMul,lap,wave,add_mul,neg_add,Real.exp_add,
    prod_mul_distrib]
  ring

end Term

def Monomial (F : C(Reading J, ℝ)) :=
  ∃ p : Term d, ∀ l i x, safe x.2 → cellRead J F l i x = p.sample J l i x

theorem Monomial.mult (f : Monomial F) (g : Monomial G) : Monomial (F*G) := by
  obtain ⟨p,h⟩ := f
  obtain ⟨q,r⟩ := g
  exact ⟨p.times q,fun l i x hx => (congrArg₂ (· * ·) (h l i x hx) (r l i x hx)).trans
    (Term.times_sample p q J i x).symm⟩

theorem mono_unit (J : Finset (Sites d)) : Monomial (1 : C(Reading J, ℝ)) := by
  refine ⟨Term.baseTerm d,fun l i x _ => ?_⟩
  simp [cellRead,Term.sample,Term.term,Term.env,Term.ambient,Term.letters,Term.baseTerm,
    SampleFn.trivial,skip,unitGrad,PL.LocalGradient.factor,rooted,script,jot,lap,wave]

end PureHeat.Charges
