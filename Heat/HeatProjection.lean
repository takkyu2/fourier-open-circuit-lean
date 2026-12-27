module

public import Heat.EnergyMode

/-! Energy pairs orthogonally with the environment and represents a single momentum coefficient. -/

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

variable {v w : Letter} {f g : ℝ → ℝ}

theorem mass_static (ht : 0 < T) (q : Environmental Y) (u : Square T (Y l)) :
    innerV T (Y l) (mass T d l) = 0 := by
  have b := (lin_mean ht).sq ht (minor_unity d)
  have k : Square T (mass T d l) := by rw [mass_eq];exact (b _ _).plus (b _ _)
  rw [innerV_fiber ht u k]
  have r (z : Env l) : cov (law T l) (fun x => Y l (z,x)) (fun x => mass T d l (z,x)) = 0 := by
    have e : (fun x => Y l (z,x)) = (fun _ => Y l (z,0)) := funext fun x => q _ _ _ _
    rw [e,cov,integral_const_mul,mass_mean ht,mul_zero]
  simp only [r,integral_zero,zero_div]

theorem Invariant.half (h : Invariant T X) (a : Idx d) :
    Same T X (Charges.simple (unity d) a (lin T)) ((1/2:ℝ) • mass T d) := by
  have p (q) := ((lin_mean h.temp).bounded h.temp (minor_unity d) q).sq
  have r := (h.linear_swap (minor_unity d) a (false,0)).plus
    (h.linear_swap (minor_unity d) a (true,0)) h.square (p _) (p _) (p _) (p _)
  rw [← mass_eq] at r
  have z := r.mul (1/2)
  rwa [smul_add,← add_smul,show (1/2:ℝ) + 1/2 = 1 by norm_num,one_smul] at z

theorem Invariant.lap_mass (h : Invariant T X) (p : 0 < s) (a : Idx d) :
    Same T X (Charges.lone (unity d) T s a) ((betaLap T s * (1/2)) • mass T d) := by
  have z := (h.identify (minor_unity d) a a p).trans ((h.half a).mul (betaLap T s))
  rwa [smul_smul] at z

end PureHeat.Charges
