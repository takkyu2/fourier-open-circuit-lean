module

public import Heat.FewPairs
public import Heat.AveragePairing

/-! No two different centered momentum factors survive in an invariant fluctuation. -/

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

variable {v : Letter}

theorem repeat_sum (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d)
    (v : Letter) (ρ : Fin N → Idx d) (z : Env l) :
    fiber ((∑ n, pointed R J φ (ρ n) v) l) z = totalOf (repeatAt R J φ v ρ z) := by
  funext x
  simp only [Finset.sum_apply,pointed,word,total,totalOf,repeatAt,fiber,Fintype.sum_prod_type]

theorem Minor.pointed (w : Minor M R) (ht : 0 < T) (J : Finset (Idx d))
    (φ : Alphabet d) (a : Idx d) (v : Letter) :
    InL2 T (Charges.pointed R J φ a v) := w.l2 ht _ _

theorem big_enough (B : ℝ) (h : 0 < δ) : ∃ N : ℕ, 0 < N ∧ B/N ≤ δ := by
  obtain ⟨N,p⟩ := exists_nat_gt (max (B/δ) 0)
  have k : (0:ℝ) < N := (le_max_right _ _).trans_lt p
  refine ⟨N,by exact_mod_cast k,(div_le_iff₀ k).mpr ?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ h).mp ((le_max_left _ _).trans_lt p)).le

theorem Invariant.mixed_zero (h : Invariant T X) (w : Minor M R) (ha : a ∈ J)
    (m : Centered T (φ a)) (g : Centered T v) (e : c ∉ J) :
    Invisible T X (pointed R J φ c v) := by
  apply h.null
  intro δ k
  let B := (((J.card*(J.card+1):ℕ):ℝ) * M^2)
  obtain ⟨N,p,b⟩ := big_enough B k
  obtain ⟨ρ,r,t⟩ := many h.dim a J N
  let f := fun n => pointed R J φ (ρ n) v
  have l2 (n) : InL2 T (f n) := w.pointed h.temp _ _ _ _
  refine ⟨ave f,Same.ave p h.square (w.pointed h.temp _ _ _ _) l2
    (fun n => h.move w φ v (t n).1 e),?_⟩
  filter_upwards [InL2.ave l2,InL2.sum univ l2,eventually_embed r,
    eventually_all.mpr (fun n => eventually_distinct (insert (ρ n) J))]
      with l u y i q
  refine ⟨u,(sq_ave T p l ?_).trans b⟩
  refine sqV_uniform h.temp y (fun z => ?_)
  unfold f
  rw [repeat_sum]
  exact repeat_ms h.temp w ha m g z t i q


theorem pointed_erase (R : Weights d) (J : Finset (Idx d)) (φ : Alphabet d)
    (p : a ∈ J) :
    pointed R (J.erase a) φ a (φ a) = word R J φ := by
  simp [pointed,insert_erase p]

theorem Invariant.product_zero (h : Invariant T X) (w : Minor M R) (ha : a ∈ J)
    (m : Centered T (φ a)) (hc : c ∈ J) (g : Centered T (φ c)) (e : a ≠ c) :
    Invisible T X (word R J φ) := by
  rw [← pointed_erase R J φ hc]
  exact h.mixed_zero w (mem_erase.mpr ⟨e,ha⟩) m g (notMem_erase _ _)

end PureHeat.Charges
