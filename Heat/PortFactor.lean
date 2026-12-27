module

public import Heat.FreshOffsets

/-! Conditional cancellation over one exponential momentum coordinate. -/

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

variable {N : ℕ} {ρ : Fin N → Idx d}

abbrev Centered (T : ℝ) (v : Letter) := (∫ u, v u ∂Gate.law T) = 0

theorem value_mp (ht : 0 < T) (p : Port (SitesOf l)) :
    MeasurePreserving (value p) (law T l) (Gate.law T) :=
  port_eval (E:=Wire l) (fun _ => ht) p.1 p.2

theorem port_factor (ht : 0 < T) (p : Port (SitesOf l)) {g : ℝ → ℝ}
    {f : Gas l → ℝ} (m : Measurable g) (k : Measurable f)
    (h : ∀ x y, f (singlePort p (x,y)) = f y) :
    (∫ x, g (value p x) * f x ∂law T l) =
      (∫ q, g q ∂Gate.law T) * ∫ x, f x ∂law T l := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have b : Measurable fun x => g (value p x) * f x := (m.comp (value_meas p)).mul k
  rw [← expect_push (single_mp ht p) b,← expect_push (value_mp ht p) m,← integral_prod_mul]
  exact integral_congr_ae (ae_of_all _ fun ⟨x,y⟩ => by
    simp only [single_val,h])

theorem Minor.script_meas (w : Minor M R) (J : Finset (Idx d))
    (φ : Alphabet d) (i : SitesOf l) : Measurable (script R J φ l i) :=
  ((w.meas l i).comp measurable_fst).mul (Finset.measurable_fun_prod _ fun a _ =>
    (φ a).cont.measurable.comp ((value_meas _).comp measurable_snd))

theorem Minor.script_bound (w : Minor M R) (J : Finset (Idx d)) (φ : Alphabet d)
    (i : SitesOf l) (x : Box l) (hx : safe x.2) : |script R J φ l i x| ≤ M := by
  induction J using Finset.induction_on with
  | empty => simpa [script] using w.size l i x.1
  | @insert a J ha ih =>
    rw [script_insert _ _ ha,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((φ a).small _ (pos_at _ hx))).trans ih


theorem script_off (R : Weights d) (φ : Alphabet d) (z : Env l)
    {p : Port (SitesOf l)} (h : p ∉ supportAt J l i) (x y : Gas l) :
    script R J φ l i (z,singlePort p (x,y)) = script R J φ l i (z,y) := by
  simp only [script,jot]
  refine congrArg (R l i z * ·) (prod_congr rfl fun b hb => ?_)
  have e : loc b l i ≠ p := fun g => h (mem_image.mpr ⟨b,hb,g⟩)
  rw [single_off e]

theorem script_decompose (R : Weights d) (φ : Alphabet d)
    (ha : a ∈ J) (i : SitesOf l) (x : Box l) :
    script R J φ l i x =
      (φ a) (value (loc a l i) x.2) * script R (J.erase a) φ l i x := by
  conv => lhs;rw [← insert_erase ha,script_insert _ _ (notMem_erase _ _)]
  rw [mul_comm]
  rfl

theorem Minor.script_fiber (w : Minor M R) (J : Finset (Idx d))
    (φ : Alphabet d) (i : SitesOf l) (z : Env l) :
    Measurable (fiber (script R J φ l i) z) :=
  (w.script_meas J φ i).comp (measurable_const.prodMk measurable_id)

theorem cross_zero {J' : Finset (Idx d)} {φ' : Alphabet d} {k : SitesOf l}
    (ht : 0 < T) (w : Minor M R) (z : Env l)
    (inj : Set.InjOn (placed l i) (J : Set (Idx d))) (ha : a ∈ J) (c : Centered T (φ a))
    (p : loc a l i ∉ supportAt J' l k) :
    cov (law T l) (fiber (script R J φ l i) z) (fiber (script R J' φ' l k) z) = 0 := by
  have e : loc a l i ∉ supportAt (J.erase a) l i := by
    intro h
    obtain ⟨b,hb,g⟩ := mem_image.mp h
    exact (mem_erase.mp hb).1 (inj (mem_erase.mp hb).2 ha g)
  have q := port_factor ht (loc a l i) (φ a).cont.measurable
    ((w.script_fiber (J.erase a) φ i z).mul (w.script_fiber J' φ' k z))
    (fun x y => by simp only [Pi.mul_apply,fiber,script_off _ _ _ e,script_off _ _ _ p])
  rw [c,zero_mul] at q
  unfold cov
  refine Eq.trans (integral_congr_ae ?_) q
  exact ae_of_all _ fun x => by
    simp only [fiber,Pi.mul_apply,script_decompose R φ ha i,mul_assoc]

end PureHeat.Charges
