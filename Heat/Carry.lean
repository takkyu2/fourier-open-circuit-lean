module

public import Heat.Rates

/-! A bounded signed current on neighboring columns of the refinement table. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Grid Classical
variable {p : Pair} {z : State} {c : Code} {r k : ℕ} {ψ : Code → ℝ} {v : ℝ}

variable {f g : Pair → ℝ} {L : State → ℝ} {B C M : ℝ}

theorem score_avg (hp : fuel p) (hv : v ∈ unit)
    (h : ∀ c, patch c p → c.r = r → c.k ≠ k → ψ c = 0) :
    (∫ u, score r ψ (p,u,v) ∂coin) = if k < width p r then ψ (address p r k) else 0 := by
  split
  next hk => simpa only [mul_one] using score_one hp hv hk h (fun _ => 1)
  next hk =>
    have x (u : ℝ) : score r ψ (p,u,v) = 0 := by
      rw [score]
      split
      next f =>
        have q : patch f.choose p := f.choose_spec.1
        rw [factor]
        split
        next e =>
          have h' : f.choose.k < width p r := by
            rw [width,← e,q.mesh_eq,q.cells.2.2.2]
            exact q.2.1
          rw [h _ q e (by omega),zero_div]
        next => rfl
      next => rfl
    simp only [x,integral_zero]

theorem score_int (r : ℕ) (ψ : Code → ℝ)
    (h : ∀ c p, patch c p → c.r = r → |ψ c| ≤ B) (hb : 0 ≤ B) (p : Pair) (v : ℝ) :
    Integrable (fun u => score r ψ (p,u,v)) coin := by
  have m : Measurable (fun u => score r ψ (p,u,v)) := by fun_prop
  exact (integrable_const _).mono' m.aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs];exact score_bound hb h _)

variable {s t : ℝ}

def carry (s t : ℝ) (c : Code) :=
  ramp s (c.k*c.h) * ramp t ((c.N - c.k : ℕ)*c.h) / c.h

def relay (s t : ℝ) (c : Code) := if c.k = c.j+1 then carry s t c else 0
def retain (s t : ℝ) (c : Code) := if c.k = c.j then carry s t c else 0

theorem carry_le (hs : 0 ≤ s) (ht : 0 ≤ t) (q : patch c p) :
    |carry s t c| ≤ s * maxCount c.r := by
  have k := c.hpos
  have a := (ramp_range hs (show 0 ≤ (c.k:ℝ)*c.h by positivity)).1
  have b := ramp_range ht (show 0 ≤ ((c.N-c.k:ℕ):ℝ)*c.h by positivity)
  rw [carry,abs_of_nonneg (div_nonneg (mul_nonneg a b.1) k.le),div_le_iff₀ k]
  apply (mul_le_of_le_one_right a b.2).trans
  apply (ramp_le _ _).trans
  rw [← mul_assoc]
  have z : (c.k:ℝ) ≤ maxCount c.r :=
    (show (c.k:ℝ) ≤ c.N by exact_mod_cast q.2.1.le).trans (patch_count q)
  gcongr


theorem charge (hs : 0 ≤ s) (ht : 0 ≤ t) (q : patch c p) :
    |relay s t c| ≤ s * maxCount c.r ∧ |retain s t c| ≤ s * maxCount c.r := by
  have z := carry_le hs ht q
  have k := (abs_nonneg _).trans z
  unfold relay retain
  constructor <;> split <;> first | exact z | rwa [abs_zero]

def differential (r : ℕ) (s t : ℝ) (z : State) :=
  score r (relay s t) z - score r (retain s t) z

theorem differential_int (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℕ) (p : Pair) (v : ℝ) :
    (∫ u, differential r s t (p,u,v) ∂coin) =
      (∫ u, score r (relay s t) (p,u,v) ∂coin) -
      (∫ u, score r (retain s t) (p,u,v) ∂coin) := by
  have a : 0 ≤ s * maxCount r := by unfold maxCount;positivity
  exact integral_sub
    (score_int r (relay s t) (fun _ _ q e => by rw [← e];exact (charge hs ht q).1) a p v)
    (score_int r (retain s t) (fun _ _ q e => by rw [← e];exact (charge hs ht q).2) a p v)

theorem differential_bound (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℕ) (z : State) :
    |differential r s t z| ≤ 2*(s * maxCount r * cost r) := by
  have a : 0 ≤ s * maxCount r := by unfold maxCount;positivity
  rw [differential,two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (score_bound a (fun _ _ q e => by rw [← e];exact (charge hs ht q).1) z)
    (score_bound a (fun _ _ q e => by rw [← e];exact (charge hs ht q).2) z))

end PureHeat.Charges
