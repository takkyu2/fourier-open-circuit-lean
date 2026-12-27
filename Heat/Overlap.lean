module

public import Heat.Track

/-! A shared matching for times in overlapping measurement bands. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Reply


open PureHeat.Lattice Stats Circuit Clock Band Response Classical
variable {X Y : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r s T : ℝ} {e : Links X d} {i : Port X} {k l m : ℤ} {n : ℕ}

theorem wide_tone (hd : dimensions d) (ha : short b a)
    (q : center a e m ∈ Set.Ioc (r-eps) (r+eps)) (l : r ≤ t) (k : t+eps ≤ r-eps+step) :
    tone (phase d a) g t e = g (t-center a e m) := by
  by_cases h : t-eps < center a e m
  · exact tone_eq (ha.spacing hd) g ⟨h,by change center a e m ≤ _; linarith [q.2]⟩
  rw [tone_off g,g_off (.inr (by linarith))]
  rintro ⟨n,p,v⟩
  have u : m = n := (ha.spacing hd).unique (e:=e) k
    ⟨q.1,by change center a e m ≤ _; linarith [q.2]⟩ ⟨by linarith,v⟩
  exact h (u.symm ▸ p)

theorem track_via (hd : dimensions d) (ha : short b a)
    (l : r ≤ t) (k : t+eps ≤ r-eps+step) (hf : e ∈ inside a d t) (z : PhaseSpace X d) :
    onTrack b a e t z = onTrack b a e r z := by
  obtain ⟨m,h,u⟩ := hf
  have hs := ha.spacing hd
  have p : r-eps < phase d a e + m := by linarith
  have q := hs.input_via 0 (t-eps) e m z
  rw [hs.read h (u.trans (eps_step t)),← hs.input_via 0 (r-eps),hs.read p (u.trans k)] at q
  exact congrArg delta q

theorem track_ms [Countable X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (e : Links X d) (r : ℝ) : ms (thermal X d T) (onTrack b a e r) = T^2 :=
  (ms_push ((ha.spacing hd).mp ht 0 (r-eps)) (measurable_transfer _ e)).trans
    (transfer_ms _ _ ht)


theorem near [Fintype X] (hd : dimensions d) (ha : short b a) (ht : 0 < T)
    (h : Fin d → ℝ) (q : center a e m ∈ Set.Ioc (r-eps) (r+eps))
    (l : r ≤ t) (k : t+eps ≤ r-eps+step) :
    cov (thermal X d T) (onTrack b a e r) (path b a h t) =
      T^2 * (drive h e * g (t-center a e m)) := by
  rw [funext (path_factor hd ha h t),cov_sum_right univ (track_lp hd ha ht e r)
    (fun f _ => (track_lp hd ha ht f t).const_mul _), sum_eq_single e]
  · rw [cov_mul_right,← wide_tone hd ha q l k]
    unfold multiplier
    by_cases he : e ∈ inside a d t
    · rw [funext (track_via hd ha l k he),cov_self,track_ms hd ha ht,mul_comm]
    rw [tone_off g he];ring
  · intro f _ hf
    rw [cov_mul_right]
    by_cases p : f ∈ inside a d t
    · rw [funext (track_via hd ha l k p)]
      obtain ⟨n,o,w⟩ := p
      have em : e ∈ active (phase d a) (r-eps) (t+eps) :=
        ⟨m,q.1,by change center a e m ≤ _;linarith [q.2]⟩
      have fm : f ∈ active (phase d a) (r-eps) (t+eps) := ⟨n,by linarith,w⟩
      unfold onTrack mesh Response.thermal
      rw [cov_push ((ha.spacing hd).mp ht 0 (r-eps)) (measurable_transfer _ e)
        (measurable_transfer _ f),transfer_other ht ((ha.spacing hd).active_matching k) em fm hf.symm,
        mul_zero]
    rw [multiplier,tone_off g p];ring
  · simp

end PureHeat.Reply
