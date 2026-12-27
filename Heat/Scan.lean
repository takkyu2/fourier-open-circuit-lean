module

public import Heat.ChartCover

/-! The cumulative bump and instantaneous current in incoming coordinates, also at all endpoints. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

def scan (w : ℝ) (F : ℝ → ℝ) (e : Wire l) (x : Frame l) :=
  ∑ m ∈ returns (phase d x.1.1) e (-w) w,
    F (-(phase d x.1.1 e + m)) * delta (loadGate e x.2.1)

theorem scan_supported (hd : dimensions d) (p : short (geometry l) x.1.1)
    (h : w ∈ Set.Ioo eps (2*eps)) {F : ℝ → ℝ} (hf : Supported F) (e : Wire l) :
    train (wiring (geometry l)) (phase d x.1.1) F e 0 0 (go (-w) 0 x).2.1 =
      scan w F e x := by
  have hs := p.spacing hd
  have := h.1
  simp only [go,replaceGas,Lattice.mesh,train_via hs]
  rw [train_wide hf _ _ _ _ (show -w+eps ≤ 0 by linarith) (show 0 ≤ w-eps by linarith),
    add_sub_cancel_right,sub_add_cancel]
  apply sum_congr rfl
  intro m hm
  obtain ⟨a,b⟩ := (mem_returns _).mp hm
  rw [zero_sub,hs.read a (b.trans (width_step h))]
  rfl

theorem scan_cumulative (hd : dimensions d) (p : short (geometry l) x.1.1)
    (h : w ∈ Set.Ioo eps (2*eps)) (e : Wire l) :
    scan w G e x =
      onWire (wiring (geometry l)) (phase d x.1.1) (fun _ => delta) (-w) 0 e x.2.1 +
      scan w dG e x := by
  have hs := p.spacing hd
  have q := (eps_pos.trans h.1).le
  obtain ⟨b,k⟩ := returns_split (phase d x.1.1) e (neg_nonpos.mpr q) q
  simp only [onWire,scan,b,sum_union k,← add_assoc,← sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro m hm
    obtain ⟨r,s⟩ := (mem_returns _).mp hm
    rw [dG,ite_eq_left (neg_nonneg.mpr s),hs.read r (s.trans (q.trans (width_step h))),loadGate]
    ring
  apply sum_congr rfl
  intro m hm
  have r := ((mem_returns _).mp hm).1
  rw [dG,ite_eq_right (not_le.mpr (neg_lt_zero.mpr r)),sub_zero]


def share (w : ℝ) (b : Bool) (i : SitesOf l) (x : Frame l) :=
  port b i x.2.1 + orientation b * sumAt (geometry l) (fun e => scan w G e x) b i

theorem share_exact (hd : dimensions d) (p : short (geometry l) x.1.1)
    (h : w ∈ Set.Ioo eps (2*eps)) (b : Bool) (i : SitesOf l) :
    component (geometry l) x.1.1 b i 0 (go (-w) 0 x).2.1 = share w b i x := by
  have k := balance_port hd p b i (neg_nonpos.mpr (eps_pos.trans h.1).le) x.2.1
  simp only [component,partialFlow,share,scan_cumulative hd p h,scan_supported hd p h dG_off,
    sumAt,sum_add_distrib,mul_add]
  unfold sumAt at k
  simp only [go,replaceGas]
  linarith

theorem positive_port (p : legal ξ) (b : Bool) (i : SitesOf l) : 0 < port b i ξ := by
  cases b
  · exact (p.1 i).1
  exact (p.1 i).2

theorem positive_component (hd : dimensions d) (p : fit x) (b : Bool) (i : SitesOf l) :
    0 < component (geometry l) x.1.1 b i 0 x.2.1 := by
  obtain ⟨r,⟨a,c⟩,q⟩ := interpolate hd p.short b i 0
  have m := (go_fit hd p (show 0-eps ≤ 0 by linarith [eps_pos]) (by norm_num [eps,step])).2
  have n := (go_fit hd p (show 0 ≤ 0+eps by linarith [eps_pos]) (by norm_num [eps,step])).1
  rw [q]
  have g : 0 < port b i (front (geometry l) x.1.1 0 x.2.1) := positive_port m.2 _ _
  have f : 0 < port b i (back (geometry l) x.1.1 0 x.2.1) := positive_port n.2 _ _
  rcases a.eq_or_lt with rfl|a
  · simpa using g
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr c) g.le) (mul_pos a f)

end PureHeat.Mechanics
