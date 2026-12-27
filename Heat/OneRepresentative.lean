module

public import Heat.ChargeSpan

/-! The same one-point representative works against every invariant. -/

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

variable {𝒜 : Set (Family d)}

theorem same_lap_limit {F : PL.LocalGradient d} (p : Tendsto F.avgAt (volumes d) (𝓝 K))
    (h : Invariant T X) (m : Minor M R) (z : timeWeight R = rooted F)
    (q : 0 < s) (a : Idx d) :
    Same T X (lone R T s a) ((K * (betaLap T s*(1/2))) • mass T d) := by
  let v := fluctLap h.temp q.le
  have g : Centered T v := lap_center _ _
  have e := h.time_weight m g a
  rw [z] at e
  refine (e.trans (h.average_gradient F g a)).trans ?_
  rw [flat_eq,← smul_smul]
  exact (h.scalar_limit ((minor_unity d).simple h.temp a v)
    (Eventually.of_forall ((g.zeroMean h.temp).budget h.temp (minor_unity d) a)) p).trans
      ((h.lap_mass q a).mul K)

theorem mass_mem (T : ℝ) (𝒜 : Set (Family d)) :
    mass T d ∈ physicalSpan T 𝒜 :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem oneTest.represent (y : oneTest T Y) (hd : dimensions d) (ht : 0 < T) :
    Representative T 𝒜 Y := by
  obtain ⟨M,R,s,a,rfl,m,q,k⟩ := y
  have r := (Untaped.simple R a (deltaLap T s)).test (m.lone ht q.le a)
  rcases k with ⟨F,z⟩|⟨n,z⟩
  · have : NeZero d := ⟨by unfold dimensions at hd;omega⟩
    obtain ⟨K,p⟩ := PL.cylinder_limit F.eval F.cont
    let c := K*(betaLap T s*(1/2))
    exact ⟨r,c • mass T d,Submodule.smul_mem _ _ (mass_mem _ _),(mass_bounded ht d).scale c,
      fun _ h => same_lap_limit p h m z q a⟩
  · exact Representative.zero r (fun _ h =>
      h.disperse m (labels_disperse hd m z) (lap_center ht q.le) a)

end PureHeat.Charges
