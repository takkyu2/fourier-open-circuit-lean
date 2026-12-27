module

public import Heat.EraseOutside
public import Heat.ClipWeight

/-! An exact factorization in the full angular and section measure. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Spatial


open PureHeat.Lattice Clock Circuit Classical
open PureHeat.PL
variable {d : ℕ} {l : Size d} {t u s r T : ℝ}
  {v : Sites d} {i : SitesOf l} {a : Charges.Lift l} {b : Bool}
  {j : Fin d} {x : Relative d} {η : ℝ}

open Charges (Lift Wire Gas Edge uniformTime)
open Band Gate
variable {o : Place d} {e : Edge d}

variable {z : Input d}

variable {y : Row d} {S : Events d} {F : Gate.State → Gate.State}

variable {q : ℝ} {p : Place d → ℝ}

open Charges (Sector actualLaw Actual)


variable {D H : Finset (Sites d)} {m U R B : ℝ}
open Charges (Reads)

open Stats
variable {f h : Notice d}

open Gibbs
variable {P : Temperature d} {c : ℝ}

open Charges (graft graft_mp weave)

def internal (S : Finset (SitesOf l)) (F : data l → ℝ) :=
  ∀ a : Lift l, Reads ↑S (Gibbs.slice F a)

theorem DependentOn.within (p : DependentOn D f) (l : Size d) :
    internal (D.image (reduce l)) (f l 0) := by
  intro a
  have k := p.reads ⟨l,0,a⟩
  rw [patch_origin] at k
  exact k

variable {S₀ : Finset (SitesOf l)} {V W : data l → ℝ}

theorem internal.swap (p : internal S₀ V) (z : data l × data l) :
    V (z.1.1,graft ↑S₀ (z.1.2,z.2.2)) = V z.1 := by
  apply p z.1.1 _ z.1.2
  · intro i hi; simp only [graft,weave,ite_eq_left hi,and_self]
  intro e he; simp only [graft,weave,Set.mem_preimage,ite_eq_left he,and_self]

def outside (c : ℝ) (S : Finset (SitesOf l)) (z : data l) := clip (rest c S z.2)

theorem outside_weight (U c : ℝ) (S : Finset (SitesOf l)) :
    Weight (baseLaw U l) (outside c S) :=
  clip_weight _ (by unfold rest; fun_prop)

theorem outside_swap (c : ℝ) (S : Finset (SitesOf l)) (z : data l × data l) :
    outside c S (z.1.1,graft ↑S (z.1.2,z.2.2)) = outside c S z.2 := by
  unfold outside rest
  congr 2
  apply sum_congr rfl
  intro i hi
  have a : i ∉ (↑S : Set (SitesOf l)) := mem_compl.mp hi
  simp only [graft,weave,ite_eq_right a]

theorem internal.factor (ht : 0 < U) (p : internal S₀ V) (m : Measurable V) (c : ℝ) :
    cov (baseLaw U l) V (outside c S₀) =
      avg (baseLaw U l) V * avg (baseLaw U l) (outside c S₀) := by
  have := prob_angles l
  have := prob_eq (SitesOf l) (Wire l) ht
  have := base_prob ht l
  let g := fun z : data l × data l => (z.1.1,graft ↑S₀ (z.1.2,z.2.2))
  have k : MeasurePreserving g ((baseLaw U l).prod (baseLaw U l)) (baseLaw U l) :=
    Product.combine (measurePreserving_fst (μ:=angles l) (ν:=angles l)) (graft_mp (l:=l) ht ↑S₀)
  unfold cov avg
  rw [← expect_push k (g:=fun z => V z * outside c S₀ z) (m.mul (outside_weight U c S₀).meas),← integral_prod_mul]
  exact integral_congr_ae (ae_of_all _ fun z => congrArg₂ (· * ·) (p.swap z) (outside_swap _ _ _))


abbrev rho (P : Temperature d) (U R : ℝ) (l : Size d) :=
  densityRatio U (profile l P R) (geometry l)

theorem rho_weight (hd : dimensions d) (g : Range P m U) (R : ℝ) (l : Size d) :
    Weight (baseLaw U l) (rho P U R l) := by
  refine ⟨ratio_meas hd ..,fun _ => Real.exp_pos _,?_⟩
  filter_upwards [plus_base g.upper l] with z hz
  exact Real.exp_le_one_iff.mpr (book_nonpos hd g z.1 hz)

theorem Split.exponential (s : Split P U R c D h l) (hd : dimensions d)
    (g : Range P m U) (k : 0 ≤ c) (p : DependentOn D h) :
    ∀ᵐ z ∂baseLaw U l, rho P U R l z =
      clip (h l 0 z) * outside c (D.image (reduce l)) z := by
  filter_upwards [plus_base g.upper l] with z b
  change Real.exp (book P U R l z) = _
  rw [s z,Real.exp_add,outside,clip,clip,min_eq_left (s.local_le hd g p z.1 z.2 b),
    min_eq_left (rest_le k _ _ b)]


theorem Split.quotient (s : Split P U R c D h l) (hd : dimensions d)
    (g : Range P m U) (k : 0 ≤ c) (p : DependentOn D h) (w : Nearby U h)
    (mV : Measurable V) (a : internal (D.image (reduce l)) V) :
    avg (localGibbs l U P R) V =
      avg (baseLaw U l) (fun z => clip (h l 0 z) * V z) /
        avg (baseLaw U l) (fun z => clip (h l 0 z)) := by
  have := base_prob g.upper l
  let W := fun z => clip (h l 0 z)
  let S := D.image (reduce l)
  let r := outside c S
  have m : Measurable W := clip_cont.measurable.comp (w.meas l 0)
  have i : internal S W := fun a _ _ u v => congrArg clip (p.within l a _ _ u v)
  have j : internal S (fun z => W z * V z) :=
    fun b _ _ u v => congrArg₂ (· * ·) (i b _ _ u v) (a b _ _ u v)
  have e := s.exponential hd g k p
  have n : avg (baseLaw U l) (rho P U R l) =
      avg (baseLaw U l) W * avg (baseLaw U l) r :=
    (integral_congr_ae e).trans (i.factor g.upper m c)
  have t : avg (baseLaw U l) (fun z => rho P U R l z * V z) =
      avg (baseLaw U l) (fun z => W z * V z) * avg (baseLaw U l) r := by
    rw [← j.factor g.upper (m.mul mV) c]
    apply integral_congr_ae
    filter_upwards [e] with z h
    rw [h,mul_right_comm]
  change avg (tilt (baseLaw U l) (rho P U R l)) V = _
  rw [(rho_weight hd g R l).expect,t,n,mul_div_mul_right _ _
    (outside_weight U c S).mass.ne']


theorem internal.sq (p : internal S₀ V) : internal S₀ (fun z => V z ^ 2) :=
  fun a _ _ u v => congrArg (· ^ 2) (p a _ _ u v)

theorem Nearby.second [NeZero d] (hd : dimensions d) (g : Range P m U) (r : 0 < R)
    {b : ℝ} (hb : b ∈ Set.Icc m U) (hc : HasCompactSupport fun x => P x-b)
    (p : Nearby U f) :
    ∃ a, Tendsto (fun l => ms (localGibbs l U P R) (f l 0)) (volumes d) (𝓝 a) := by
  obtain ⟨c,D,h,k,w,u,v,j⟩ := split_tail hd g r p hb hc
  obtain ⟨A,rA,tA⟩ := clip_mean g.upper w
  obtain ⟨a,g'⟩ := (p.weighted w).limit p g.upper
  refine ⟨a/A,(g'.div tA rA.ne').congr' ?_⟩
  filter_upwards [j] with l s
  change _ = avg (localGibbs l U P R) (fun z => f l 0 z ^ 2)
  rw [s.quotient hd g k v w ((p.meas l 0).pow_const 2) (u.within l).sq]
  simp only [avg,cov,Pi.div_apply,tiltRead,sq,mul_assoc]

end PureHeat.Spatial
