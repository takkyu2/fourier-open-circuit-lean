module

public import Heat.Spare
public import Heat.SparseRows

/-! A product identity for one pair and an arbitrary other momentum test. -/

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

theorem pair_port_mp (ht : 0 < T) (e : Wire l) :
    MeasurePreserving (fun x => (look e x).1) (law T l) (pairLaw T) := by
  have := pair_prob ht
  exact measurePreserving_fst.comp (edge_eval (net l) e ht)

theorem factor_out (ht : 0 < T) (m : Measurable f₀) (k : Measurable F)
    (h : ignores e F) (z : Env l) :
    (∫ x, f₀ (look e x).1 * F (z,x) ∂law T l) =
      (∫ p, f₀ p ∂pairLaw T) * ∫ x, F (z,x) ∂law T l := by
  have := prob_eq (SitesOf l) (Links (SitesOf l) d) ht
  have u := Gibbs.pair_mp ht (net l) e
  have b : Measurable (fun x => f₀ (look e x).1 * F (z,x)) :=
    (m.comp (measurable_fst.comp (look_meas _))).mul (k.comp (measurable_const.prodMk measurable_id))
  rw [← expect_push u b,← expect_push (pair_port_mp ht e) m,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  have w : edit e (pairPort (net l) e x) x.2 := fun _ r => pair_off r x.1 x.2
  have r : look e (pairPort (net l) e x) = look e x.1 := Product.get_plug _ _ _ _
  rw [r,h _ _ _ w]

def uses (E : ColumnAt l) (W : Window l) (f : Pair → ℝ) :=
  marked E W (fun s => f s.1)

theorem Spare.uses_meas (h : Spare E M n W) (m : Measurable f₀) (i : SitesOf l) :
    Measurable (uses E W f₀ i) :=
  (h.meas i).mul (m.comp (measurable_fst.comp ((look_meas _).comp measurable_snd)))

theorem Spare.uses_size (h : Spare E M n W) (g : Probe B f₀) (i : SitesOf l) {x : Box l}
    (hx : safe x.2) : |uses E W f₀ i x| ≤ M*B := by
  unfold uses marked
  rw [abs_mul]
  exact mul_le_mul (h.size i x hx) (g.small _ (hx.edge (net l) _).1) (abs_nonneg _) h.nn


def Aligned (E : ColumnAt l) :=
  Function.Injective ((net l).src ∘ E) ∧ Function.Injective ((net l).dst ∘ E)

theorem Aligned.inj (a : Aligned E) : Function.Injective E := fun _ _ h =>
  a.1 (congrArg (net l).src h)

theorem Aligned.other (a : Aligned E) {i j : SitesOf l}
    (h : j ≠ i) (p : edit (E i) x y) : (look (E j) x).1 = (look (E j) y).1 := by
  have k : (net l).src (E j) ≠ (net l).src (E i) := fun u => h (a.1 u)
  have v : (net l).dst (E j) ≠ (net l).dst (E i) := fun u => h (a.2 u)
  exact Prod.ext (p (Stats.A (net l) (E j)) (by simp [dual,Stats.A,Stats.B,k]))
    (p (Stats.B (net l) (E j)) (by simp [dual,Stats.A,Stats.B,v]))

theorem Spare.isolate (h : Spare E M n W) (a : Aligned E)
    (ht : 0 < T) (g : Probe B f₀) (z : Env l) (y : (∫ p, f₀ p ∂pairLaw T) = 0) (i : SitesOf l) :
    ∃ s : Finset (SitesOf l), s.card ≤ n+1 ∧ ∀ j, j ∉ s →
      cov (law T l) (fiber (uses E W f₀ i) z) (fiber (uses E W f₀ j) z) = 0 := by
  obtain ⟨s,hs,f⟩ := h.rest (E i)
  refine ⟨insert i s,(card_insert_le _ _).trans (Nat.add_le_add hs le_rfl),?_⟩
  intro j hj
  rw [mem_insert,not_or] at hj
  obtain ⟨k,v⟩ := hj
  let V := fun x => W i x * uses E W f₀ j x
  have u : ignores (E i) V := by
    intro z x y p
    simp only [V,uses,marked,h.own i z x y p,f j v z x y p,a.other k p]
  have b := factor_out ht g.meas ((h.meas i).mul (h.uses_meas g.meas j)) u z
  rw [y,zero_mul] at b
  convert b using 1
  unfold cov
  exact integral_congr_ae (ae_of_all _ fun _ => by simp only [fiber,Pi.mul_apply,uses,marked];ring)

end PureHeat.Charges
