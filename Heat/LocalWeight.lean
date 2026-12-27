module

public import Heat.ZeroFill
public import Heat.CutInterval
public import Heat.Empirical

/-! Balance the constant tail against raw initial momenta on one fixed finite set. -/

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

abbrev data (l : Size d) := Sample (geometry l)

def book (P : Temperature d) (U R : ℝ) (l : Size d) (z : data l) :=
  ∑ i, -beta U (profile l P R i) * Lattice.energy (geometry l) i 0 z

def excess (P : Temperature d) (c U : ℝ) (x : Space d) := c - beta U (P x)

def perturb (P : Temperature d) (c U R : ℝ) (H : Finset (Sites d)) : Notice d :=
  fun l i z => ∑ v ∈ H, excess P c U (position R v) * cellRead 0 v l i z

def rawSum (D : Finset (Sites d)) : Notice d := fun l i z =>
  ∑ v ∈ D, (z.2.1.1 (recenter l i v) + z.2.1.2 (recenter l i v))

def localPart (f : Notice d) (c : ℝ) (D : Finset (Sites d)) : Notice d :=
  fun l i z => f l i z - c * rawSum D l i z

def rest (c : ℝ) (S : Finset (SitesOf l)) (x : Gas l) :=
  -c * ∑ i ∈ Sᶜ, (x.1.1 i + x.1.2 i)

theorem near_perturb (hd : dimensions d) (ht : 0 < U) (P : Temperature d) (c R : ℝ)
    (H : Finset (Sites d)) : Nearby U (perturb P c U R H) :=
  near_sum ht H (F:=fun v l i z => excess P c U (position R v)*cellRead 0 v l i z)
    (fun v _ => (near_cell hd ht 0 v).scale _)

theorem near_rawSum (hd : dimensions d) (ht : 0 < U) (D : Finset (Sites d)) :
    Nearby U (rawSum D) := by
  have p := near_sum ht D
    (F:=fun v l i z => rawRead 0 false v l i z + rawRead 0 true v l i z)
    (fun v _ => (near_raw hd ht 0 false v).plus (near_raw hd ht 0 true v))
  have k (l : Size d) (z : data l) : mesh (geometry l) z.1.1 0 0 z.2 = z.2 :=
    (z.1.2.spacing hd).route_self _ _
  unfold rawSum
  simpa only [rawRead,k,Circuit.port,Bool.false_eq_true,ite_false,ite_true] using p

theorem near_local (hd : dimensions d) (ht : 0 < U) (p : Nearby U f) (c : ℝ)
    (D : Finset (Sites d)) : Nearby U (localPart f c D) :=
  p.minus ((near_rawSum hd ht D).scale c)


theorem DependentOn.balance (p : DependentOn D f) (c : ℝ) :
    DependentOn D (localPart f c D) := by
  intro o y w a
  rw [localPart,localPart,p o y w a]
  congr 2
  exact sum_congr rfl fun v hv =>
    let k := a.1 (siteMap o v) (mem_image_of_mem _ hv)
    congrArg₂ (· + ·) k.1 k.2

theorem home_reduce (l : Size d) : recenter l 0 = reduce l := by
  ext1 v
  simp [recenter]

theorem can_read (D : Finset (Sites d)) : ∀ᶠ l in volumes d,
    Set.InjOn (reduce l) ↑D := by
  have k (v : Sites d) : ∀ᶠ l in volumes d, reprSite l (reduce l v) = v := by
    obtain ⟨b,p⟩ := (Set.finite_range (fun j => |(v j : ℝ)|)).bddAbove
    filter_upwards [eventually_wide d b] with l h
    exact h.exact (fun j => p (Set.mem_range_self j))
  filter_upwards [D.eventually_all.mpr fun v _ => k v] with l h v a w b e
  exact (h v a).symm.trans ((congrArg (reprSite l) e).trans (h w b))

theorem split_book (hd : dimensions d) (g : SupportedIn (excess P c U) B)
    (b : 0 ≤ B) (r : 0 < R) (h : Wide l (B*R)) (z : data l) :
    book P U R l z = perturb P c U R (windowSites d (B*R)) l 0 z -
      c * Circuit.energy z.2 := by
  have a := torus_sum b r h g (fun i => Lattice.energy (geometry l) i 0 z)
  simp only [perturb,cellRead,home_reduce,← a,← Response.total_heat hd (geometry l) 0 z,mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold profile excess sampled
  ring


theorem exterior (k : Set.InjOn (reduce l) ↑D) (f : Notice d) (z : data l) :
    f l 0 z - c * Circuit.energy z.2 =
      localPart f c D l 0 z + rest c (D.image (reduce l)) z.2 := by
  rw [Circuit.energy,← sum_add_sum_compl (D.image (reduce l)),sum_image k,localPart,rawSum,
    home_reduce,rest]
  ring

def Split (P : Temperature d) (U R c : ℝ) (D : Finset (Sites d)) (f : Notice d)
    (l : Size d) :=
  ∀ z : data l, book P U R l z = f l 0 z + rest c (D.image (reduce l)) z.2

theorem split_tail (hd : dimensions d) (g : Range P m U) (r : 0 < R) (p : Nearby U f)
    {b : ℝ} (hb : b ∈ Set.Icc m U) (hc : HasCompactSupport fun x => P x-b) :
    ∃ (c : ℝ) (D : Finset (Sites d)) (h : Notice d), 0 ≤ c ∧ Nearby U h ∧
      DependentOn D f ∧ DependentOn D h ∧ ∀ᶠ l in volumes d, Split P U R c D h l := by
  obtain ⟨B,_,bp,_,q,_⟩ := test_bounds (P.continuous.sub continuous_const) hc
  let c := beta U b
  have h : SupportedIn (excess P c U) B :=
    fun x a => q x fun t => a (by rw [excess,sub_eq_zero.mp t];exact sub_self _)
  let H := windowSites d (B*R)
  have k := near_perturb hd g.upper P c R H
  obtain ⟨D,u,v⟩ := (p.near.and k.near).exists
  refine ⟨c,D,localPart _ c D,sub_nonneg.mpr
    (one_div_le_one_div_of_le (g.positive.trans_le hb.1) hb.2),near_local hd g.upper k _ _,
    u,v.balance c,?_⟩
  filter_upwards [eventually_wide d (B*R),can_read D] with l a w z
  exact (split_book hd h bp.le r a z).trans (exterior w _ _)

end PureHeat.Spatial
