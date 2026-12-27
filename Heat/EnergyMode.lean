module

public import Heat.TimeWeight

/-! The centered full Hamiltonian as a fluctuation, with exact norm and conditional mean. -/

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

theorem mass_eq (T : ℝ) (d : ℕ) :
    mass T d = simple (unity d) (false,0) (lin T) + simple (unity d) (true,0) (lin T) := by
  funext l x
  have z : reduce l 0 = 0 := by ext;simp [reduce]
  simp [mass,Circuit.energy,simple,unity,flat,lin,loc,Reply.projectPort,PL.recenter,z,
    value,Stats.pick,volumeOf,sum_add_distrib,sum_sub_distrib]
  ring

theorem mass_fixed (hd : dimensions d) (T t : ℝ) :
    shift t (mass T d) = mass T d := by
  funext l x
  exact congrArg (· - 2 * volumeOf l * T) (conservation (x.1.1.2.spacing hd) 0 t x.2)

theorem mass_ms (ht : 0 < T) (l : Size d) :
    sqV T (mass T d l) = 2 * T^2 := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have k : Measurable (fun z : Gas l => Circuit.energy z - 2 * volumeOf l * T) :=
    by unfold Circuit.energy;fun_prop
  have m := (ms_push (measurePreserving_snd (μ:=base l) (ν:=law T l)) k).trans
    (equilibrium_heat (Wire l) (SitesOf l) ht)
  rw [sqV,div_eq_iff (vol_pos l).ne']
  exact m.trans (by unfold volumeOf;ring)

theorem mass_bounded (ht : 0 < T) (d : ℕ) : Bounded T (mass T d) := by
  refine Bounded.of_le ?_ (Eventually.of_forall fun l => (mass_ms ht l).le)
  rw [mass_eq]
  exact ((lin_mean ht).bounded ht (minor_unity d) _).sq.plus
    ((lin_mean ht).bounded ht (minor_unity d) _).sq

theorem mass_mean (ht : 0 < T) (z : Env l) :
    (∫ x, mass T d l (z,x) ∂law T l) = 0 := by
  have := prob_eq (SitesOf l) (Wire l) ht
  have k (b : Bool) :
      (∫ x, simple (unity d) (b,0) (lin T) l (z,x) ∂law T l) = 0 := by
    let g (i) (x : Gas l) := lin T (value (loc (b,0) l i) x)
    have h (i) (_ : i ∈ univ) : Integrable (g i) (law T l) :=
      ((lin_mean ht).lp.comp_measurePreserving (value_mp ht _)).integrable (by norm_num)
    simp only [simple,unity,flat,one_mul]
    exact (integral_finsetSum univ h).trans (sum_eq_zero fun i _ =>
      (expect_push (value_mp ht _) (lin_mean ht).meas).trans (lin_mean ht).zero)
  have r (b : Bool) : Integrable (fun x => simple (unity d) (b,0) (lin T) l (z,x)) (law T l) := by
    simp only [simple,unity,flat,one_mul]
    exact integrable_finsetSum _ fun i _ =>
      ((lin_mean ht).lp.comp_measurePreserving (value_mp ht _)).integrable (by norm_num)
  rw [mass_eq]
  simp only [Pi.add_apply]
  rw [integral_add (r false) (r true),k,k,add_zero]

end PureHeat.Charges
