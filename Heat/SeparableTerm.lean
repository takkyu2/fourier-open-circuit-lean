module

public import Heat.GradientProduct
public import Heat.ReadingMap

/-! Factorized observables for moments, phase, labels and internal coordinates. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open PureHeat.Lattice Clock Circuit Classical Gate Stats Gibbs
variable {d : ℕ} {l : Size d} {T t u B C K M ε δ : ℝ} {i h : SitesOf l}
  {X Y Z : Family d} {W : Window l} {x y : Gas l}
  {J : Finset (Sites d)} {𝒜 : Set (Family d)}

structure SampleFn (A : Type) [MeasurableSpace A] where
  ev : A → ℝ
  meas : Measurable ev
  bd : ∀ a, |ev a| ≤ 1

namespace SampleFn
variable {A : Type} [MeasurableSpace A]

def trivial (A : Type) [MeasurableSpace A] : SampleFn A :=
  ⟨fun _ => 1,measurable_const,fun _ => by simp⟩

def times (p q : SampleFn A) : SampleFn A :=
  ⟨fun x => p.ev x * q.ev x,p.meas.mul q.meas,fun x => prod_small (p.bd x) (q.bd x)⟩

end SampleFn

structure TapeFn extends SampleFn ℝ where
  slope : ℝ
  nn : 0 ≤ slope
  diff : ∀ x y, |ev x - ev y| ≤ slope * |x-y|

def skip : TapeFn := ⟨SampleFn.trivial ℝ,0,le_rfl,by simp [SampleFn.trivial]⟩

def TapeFn.times (p q : TapeFn) : TapeFn where
  toSampleFn := p.toSampleFn.times q.toSampleFn
  slope := p.slope + q.slope
  nn := add_nonneg p.nn q.nn
  diff x y := by
    rw [add_mul]
    exact (prod_shift (q.bd x) (p.bd y)).trans (add_le_add (p.diff x y) (q.diff x y))

structure Term (d : ℕ) where
  clock : SampleFn ℝ
  grad : PL.LocalGradient d
  small : SmallG grad
  label : Sites d → SampleFn (Mark d)
  rate : Idx d → ℝ
  nn : ∀ a, 0 ≤ rate a
  internal : Tape d → TapeFn

namespace Term

def baseTerm (d : ℕ) : Term d where
  clock := SampleFn.trivial _
  grad := unitGrad d
  small _ := by simp [unitGrad]
  label _ := SampleFn.trivial _
  rate _ := 0
  nn _ := le_rfl
  internal _ := skip

def times (p q : Term d) : Term d where
  clock := p.clock.times q.clock
  grad := gradMul p.small q.small
  small _ := prod_small (p.small _) (q.small _)
  label v := (p.label v).times (q.label v)
  rate v := p.rate v + q.rate v
  nn v := add_nonneg (p.nn v) (q.nn v)
  internal v := (p.internal v).times (q.internal v)

end Term

end PureHeat.Charges
