module

public import Heat.FromTwoCuts

/-! Pointwise limits through both edges of a pulse and the oscillator square root. -/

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

def PositiveLimit (x : Relative d) (p : Place d → ℝ) :=
  ∃ a, 0 < a ∧ Tendsto p (approach x) (𝓝 a)

theorem temperature_limit (hd : dimensions d) (x : Relative d) (t : ℝ)
    (b : Bool) (v : Sites d) :
    ∀ᵐ r ∂uniformTime, ∀ z : Input d, safe z.1 →
      PositiveLimit x (componentAt z r t b v) ∧ Converges x (slopeAt z r t b v) := by
  filter_upwards [raw_limit hd x (t-eps),raw_limit hd x (t+eps),converge_pulse x t b v G_cont,
    converge_pulse x t b v g_cont] with r f h k m z hz
  rcases eq_or_neBot (approach x) with a|a
  · exact ⟨⟨1,zero_lt_one,a.symm ▸ tendsto_bot⟩,⟨0,a.symm ▸ tendsto_bot⟩⟩
  obtain ⟨p,rp⟩ := f z b v
  obtain ⟨q,rq⟩ := h z b v
  obtain ⟨c,k⟩ := k
  obtain ⟨w,m⟩ := m
  have pc : c ∈ Set.Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto k
    (Eventually.of_forall fun o => (smoothed hd z r t b v o).1)
  have pp : 0 < p := by
    obtain ⟨o,e⟩ := rp.exists
    exact e ▸ raw_pos hd hz r (t-eps) b v o
  have pq : 0 < q := by
    obtain ⟨o,e⟩ := rq.exists
    exact e ▸ raw_pos hd hz r (t+eps) b v o
  refine ⟨⟨(1-c)*p+c*q,?_,?_⟩,⟨w*(q-p),?_⟩⟩
  · rcases pc.2.eq_or_lt with h|h
    · rw [h];simpa using pq
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) pp) (mul_nonneg pc.1 pq.le)
  · refine (((k.const_sub 1).mul_const p).add (k.mul_const q)).congr' ?_
    filter_upwards [rp,rq] with o u v'
    rw [← u,← v']
    exact (smoothed hd z r t b v o).2.1.symm
  refine (m.mul_const (q-p)).congr' ?_
  filter_upwards [rp,rq] with o u v'
  rw [← u,← v']
  exact (smoothed hd z r t b v o).2.2.symm

theorem speed_limit (hd : dimensions d) (x : Relative d) (t : ℝ)
    (v : Sites d) : ∀ᵐ r ∂uniformTime, ∀ z : Input d, safe z.1 →
      Converges x (spinAt z r t v) := by
  filter_upwards [temperature_limit hd x t true v] with r a z hz
  obtain ⟨⟨p,hp,u⟩,⟨q,w⟩⟩ := a z hz
  let f := fun x : ℝ × ℝ => spinV x.1 x.2 (z.2 v+t)
  have k : ContinuousAt f (p,q) := by
    have e : 2 * radius p ≠ 0 := by unfold radius; positivity
    unfold f spinV radial Lattice.omega
    have g : Continuous (fun x : ℝ × ℝ => radius x.1) := by unfold radius;fun_prop
    exact (((continuousAt_snd.div_const _).div (continuousAt_const.mul g.continuousAt)
      e).mul continuousAt_const).sub ((g.continuousAt.mul continuousAt_const).mul continuousAt_const)
  refine ⟨f (p,q),(k.tendsto.comp (u.prodMk_nhds w)).congr' ?_⟩
  filter_upwards [index_eventually v x] with o h
  rw [spinAt,vel,ite_eq_left (restrict_safe o hz),speed]
  rw [show (noise o z).2 (siteMap o v) = z.2 v from congrArg z.2 h]
  rfl

end PureHeat.Spatial
