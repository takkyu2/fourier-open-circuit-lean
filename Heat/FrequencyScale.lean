module

public import Heat.SlowMode

/-! Choosing a smoothing scale inverse to the square root of frequency. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Frequency


open PureHeat.Lattice Reply Band Circuit Clock Real Classical
variable {d : ℕ} [NeZero d] {f l : Sites d → ℝ} {a : Sites d → ℝ}
  {x h : Fin d → ℝ} {i : Sites d} {j : Fin d} {k : ℤ} {n R m : ℕ}
  {M L A H ω θ v t T : ℝ}

variable {F : ℝ → Sites d → ℝ} {β : ℝ}

theorem smoothed_size (hd : dimensions d) (hA : 0 ≤ A) (hR : 0 < R)
    (hs : ω/2 ≤ sin β) (b : ∀ θ, Bdd (F θ) A) (p : Beats F β) (q : Approx k F β M)
    (θ : ℝ) (i : Sites d) :
    ω * |chain (F θ) (spanSteps R) k i| ≤ 2*(M + 8*A/(R:ℝ)^2) := by
  apply (p.mean k (spanSteps R)).norm hs _ θ i
  have z := q.mean hd (2*R^2)
  rw [show 2*(2*R^2) = spanSteps R by unfold spanSteps;omega] at z
  exact fun y u => (abs_sub_le _ _ _).trans
    (add_le_add (z y u) (smoothed hd (b _) hA hR k u))

theorem integer_scale (hw : 0 < ω) (hu : ω ≤ 1) :
    ∃ R : ℕ, 0 < R ∧ 64 ≤ ω * (R:ℝ)^2 ∧ ω * (R:ℝ)^2 ≤ 256 := by
  let v := √(64 / ω)
  have p : v^2 = 64 / ω := Real.sq_sqrt (by positivity)
  have z : 1 ≤ v :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr ((le_div_iff₀ hw).mpr (by linarith))
  have l := Nat.le_ceil v
  have u : (⌈v⌉₊:ℝ) < v+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨⌈v⌉₊,by exact_mod_cast (by linarith : (0:ℝ) < ⌈v⌉₊),?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ hw,← p]
    exact pow_le_pow_left₀ (by linarith) l _
  · have y := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ⌈v⌉₊)
      (by linarith : (⌈v⌉₊:ℝ) ≤ 2*v) 2
    have w := (eq_div_iff hw.ne').mp p
    linarith [mul_le_mul_of_nonneg_left y hw.le]


theorem improve_bound (hd : dimensions d) (hw : 0 < ω) (hu : ω ≤ 1)
    (hs : ω/2 ≤ sin β) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (b : ∀ θ, Bdd (F θ) A) (p : Beats F β) (q : Approx k F β (ω*H))
    (θ : ℝ) (i : Sites d) : |F θ i| ≤ 514*H+A/4 := by
  obtain ⟨R,hR,yr,y⟩ := integer_scale hw hu
  have l := smoothed_size hd hA hR hs b p q (θ+((2*R^2:ℕ):ℝ)*β) i
  have v : 8*A/(R:ℝ)^2 ≤ ω * A / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right yr hA]
  have u : |chain (F (θ+((2*R^2:ℕ):ℝ)*β)) (spanSteps R) k i| ≤ 2*H+A/4 := by
    apply le_of_mul_le_mul_left _ hw
    linarith
  have r := q.advance hd (2*R^2) θ i
  rw [show 2*(2*R^2) = spanSteps R by unfold spanSteps;omega] at r
  have v' : ((2*R^2:ℕ):ℝ)*(ω*H) ≤ 512*H := by
    push_cast
    linarith [mul_le_mul_of_nonneg_right y hH]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp r,abs_le.mp u]

theorem resolve (hd : dimensions d) (hw : 0 < ω) (hu : ω ≤ 1)
    (hs : ω/2 ≤ sin β) (hH : 0 ≤ H)
    (b : ∀ θ, Bdd (F θ) A) (p : Beats F β) (q : Approx k F β (ω*H))
    (θ : ℝ) (i : Sites d) : |F θ i| ≤ 700*H := by
  let S := Set.range (fun z : ℝ × Sites d => |F z.1 z.2|)
  have hb : BddAbove S := ⟨A,by rintro _ ⟨z,rfl⟩;exact b _ _⟩
  have r (θ) : Bdd (F θ) (sSup S) :=
    fun i => le_csSup hb ⟨(θ,i),rfl⟩
  have u : 0 ≤ sSup S := (abs_nonneg _).trans (r θ i)
  have y : sSup S ≤ 514*H + sSup S/4 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z,rfl⟩
    exact improve_bound hd hw hu hs hH u r p q z.1 z.2
  exact (r θ i).trans (by linarith)

end PureHeat.Frequency
