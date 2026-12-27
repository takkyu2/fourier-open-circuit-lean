module

public import Heat.ExtractTwo

/-! A finite telescope of weak comparisons, one active edge at a time. -/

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

theorem Same.change {U V : Family d} (a : Same T X U V) (h : Invariant T X)
    (e : ∀ᶠ l in volumes d, Square T (Y l) ∧ Square T (Z l) ∧ Square T (U l) ∧
      Square T (V l) ∧ ∀ x, Y l x-Z l x = U l x-V l x) :
    Same T X Y Z := by
  unfold Same at *
  refine a.congr' ?_
  filter_upwards [h.square,e] with l f p
  obtain ⟨q,r,s,t,y⟩ := p
  simp only [innerV,← sub_div,← cov_sub_right f.lp s.lp t.lp,← cov_sub_right f.lp q.lp r.lp]
  simp_rw [y]

theorem Invariant.insert_edge (h : Invariant T X) (w : Minor M R)
    (p : t ≤ u) (q : u ≤ t+step) (g : j ∉ U) (J : Finset (Idx d)) (φ : Alphabet d) :
    Same T X (read t (total (mixed t u U R J φ)))
      (read t (total (mixed t u (insert j U) R J φ))) := by
  have f : Probe 1 (testAt J φ j) := duplex_probe _ _
  have a := mask_frame w h.dim p q U J φ j
  apply (h.link w.nn a f f (identity_link f)).change h
  filter_upwards [a] with l m
  have b := slide_mp h.dim h.temp l 0 t
  have c := slide_mp h.dim h.temp l 0 u
  refine ⟨(w.mix_sq h.dim h.temp _ _ _ _ _ _).pull b,
    (w.mix_sq h.dim h.temp _ _ _ _ _ _).pull b,
    (m.before.square f h.temp).pull b,(m.after.square f h.temp).pull c,fun x => ?_⟩
  simp only [read,transfer,total,attach,totalOf,marked,observe,slide_via h.dim]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e := mix_gap h.dim q g R J φ i (slide 0 t x)
  rw [slide_via h.dim] at e
  exact e

theorem Invariant.stencil (h : Invariant T X) (w : Minor M R)
    (p : t ≤ u) (q : u ≤ t+step) (J : Finset (Idx d)) (φ : Alphabet d) (U : Finset (Edge d)) :
    Same T X (read t (word R J φ)) (read t (total (mixed t u U R J φ))) := by
  induction U using Finset.induction_on with
  | empty =>
    have e : mixed t u ∅ R J φ = script R J φ := by
      funext l i x
      simp [mixed,part,chooseBy,selected,script]
    rw [e]
    exact Same.refl _ _ _
  | @insert a U ha ih => exact ih.trans (h.insert_edge w p q ha J φ)

end PureHeat.Charges
