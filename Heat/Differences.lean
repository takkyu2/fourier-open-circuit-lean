module

public import Heat.Displacement

/-! Directional differences and the two interleaved approximate elliptic equations. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Lattice


variable {d : ℕ} {j l : Fin d} {M C : ℝ} {f g : Sites d → ℝ}


def shift (j : Fin d) (n : ℕ) (x : Sites d) : Sites d := x + Pi.single j (n:ℤ)
def diff (j : Fin d) (n : ℕ) (f : Sites d → ℝ) (x : Sites d) := f (shift j n x) - f x

@[simp] theorem shift_zero (j : Fin d) (x : Sites d) : shift j 0 x = x := by simp [shift]
theorem shift_succ (j : Fin d) (n : ℕ) (x : Sites d) :
    shift j (n+1) x = axes d j (shift j n x) := by
  unfold shift; push_cast
  rw [Pi.single_add,← add_assoc]; rfl

theorem shift_after (j l : Fin d) (n : ℕ) (x : Sites d) :
    shift j n (axes d l x) = axes d l (shift j n x) := by
  change x + Pi.single l 1 + _ = x + _ + Pi.single l 1
  exact add_right_comm _ _ _

theorem shift_before (j l : Fin d) (n : ℕ) (x : Sites d) :
    shift j n ((axes d l).symm x) = (axes d l).symm (shift j n x) := by
  apply (axes d l).injective
  rw [← shift_after,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem diff_step (j l : Fin d) (n : ℕ) (f : Sites d → ℝ) :
    diff j n (lazyStep (axes d) l f) = lazyStep (axes d) l (diff j n f) := by
  ext x
  simp only [diff,lazyStep,shift_after,shift_before]
  ring

def Bdd (f : Sites d → ℝ) (M : ℝ) := ∀ x, |f x| ≤ M
def ErrorAt (j : Fin d) (f g : Sites d → ℝ) (C : ℝ) :=
  ∀ x, |g x - lazyStep (axes d) j f x| ≤ C

def Defect (j : Fin d) (f : Sites d → ℝ) (C : ℝ) :=
  ∃ g, ErrorAt j f g C ∧ (g = f ∨ ∃ l, ErrorAt l g f C)

theorem ErrorAt.increment (h : ErrorAt j f g C) (i : Fin d) (n : ℕ) :
    ErrorAt j (Lattice.diff i n f) (Lattice.diff i n g) (2*C) := by
  intro x
  rw [← diff_step]
  unfold Lattice.diff
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h x),abs_le.mp (h (shift i n x))]

theorem Defect.increment (h : Defect j f C) (i : Fin d) (n : ℕ) :
    Defect j (Lattice.diff i n f) (2*C) := by
  obtain ⟨g,p,rfl|⟨l,k⟩⟩ := h
  · exact ⟨_,p.increment i n,.inl rfl⟩
  · exact ⟨_,p.increment i n,.inr ⟨l,k.increment i n⟩⟩

theorem Bdd.increment (h : Bdd f M) (i : Fin d) (n : ℕ) : Bdd (Lattice.diff i n f) (2*M) := by
  intro x
  exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq (two_mul _).symm)

theorem lazy_bound (h : Bdd f M) (l : Fin d) : Bdd (lazyStep (axes d) l f) M := by
  intro x
  unfold lazyStep
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h x),abs_le.mp (h (axes d l x)),
    abs_le.mp (h ((axes d l).symm x))]


theorem coupled (j : Fin d) (f : Sites d → ℝ) (n : ℕ) (x : Sites d) :
    diff j (n+1) (lazyStep (axes d) j f) x =
      (diff j n f x + diff j n f (axes d j x) + diff j (n+2) f x +
        diff j (n+2) f ((axes d j).symm x))/4 := by
  have h : shift j (n+2) ((axes d j).symm x) = shift j (n+1) x := by
    rw [shift_before,shift_succ j (n+1),Equiv.symm_apply_apply]
  unfold diff lazyStep
  rw [h,shift_succ j (n+1),shift_succ,shift_after,Equiv.symm_apply_apply]
  ring

theorem half_bound (n : ℕ) (a b : ℝ) (h : Bdd (diff j n f) a) (k : Bdd (diff j (n+2) f) b) :
    Bdd (diff j (n+1) (lazyStep (axes d) j f)) ((a+b)/2) := by
  intro x
  rw [coupled,abs_le]
  constructor <;> linarith [abs_le.mp (h x),abs_le.mp (h (axes d j x)),
    abs_le.mp (k x),abs_le.mp (k ((axes d j).symm x))]

theorem ErrorAt.propagate (h : ErrorAt j f g C) (k : Bdd (lazyStep (axes d) j f) M) :
    Bdd g (M+C) := by
  intro x
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h x),abs_le.mp (k x)]

theorem Defect.smooth (h : Defect j f C) (hc : 0 ≤ C)
    (n : ℕ) (a b : ℝ) (g : Bdd (diff j n f) a) (k : Bdd (diff j (n+2) f) b) :
    Bdd (diff j (n+1) f) ((a+b)/2 + 4*C) := by
  obtain ⟨u,e,r⟩ := h
  have g' := half_bound n a b g k
  rw [diff_step] at g'
  have l := (e.increment j (n+1)).propagate g'
  rcases r with rfl|⟨i,r⟩
  · exact fun x => (l x).trans (by linarith)
  · exact fun x => (((r.increment j (n+1)).propagate (lazy_bound l i)) x).trans (by linarith)

end PureHeat.Lattice
