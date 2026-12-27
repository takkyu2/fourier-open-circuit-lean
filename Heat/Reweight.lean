module

public import Heat.ScoreBound
public import Heat.OneTape

/-! Exact conditional identities supported on the self and reflected branches. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges


open Gate Grid Classical
variable {p : Pair} {z : State} {c : Code} {r k : ℕ} {ψ : Code → ℝ} {v : ℝ}

/-- A test with prescribed incoming and outgoing conditional means. -/
structure Link (f g : Pair → ℝ) (M : ℝ) (L : State → ℝ) : Prop where
  meas : Measurable L
  small : ∀ z, clean z → |L z| ≤ M
  sides : ∀ p, fuel p → ∀ v, ready v →
    (∫ u, L (p,u,v) ∂coin) = f p ∧
    (∫ u, L (backward (p,v,u)) ∂coin) = g p

def pick (c : Code) : ℝ := if c.j = c.k then 1 else 0
def mirror (c : Code) : ℝ := if c.j+c.k+1 = c.N then 1 else 0

theorem pick_symmetric : pick ∘ Code.rev = pick :=
  funext fun c => by simp [pick,Code.rev,eq_comm]

theorem mirror_symmetric : mirror ∘ Code.rev = mirror :=
  funext fun c => by simp [mirror,Code.rev,add_comm]

theorem pick_bound (c : Code) : |pick c| ≤ 1 := by
  unfold pick;split <;> norm_num

theorem mirror_bound (c : Code) : |mirror c| ≤ 1 := by
  unfold mirror;split <;> norm_num

theorem score_reversed (r : ℕ) (h : clean z) (ψ : Code → ℝ) :
    score r ψ (backward z) = score r (ψ ∘ Code.rev) (flip z) := by
  rw [score_turn h.backward_clean,redo]

def firstBin (p : Pair) (r : ℕ) := cell p.1 (mesh r (p.1+p.2))
def lastBin (p : Pair) (r : ℕ) := cell p.2 (mesh r (p.1+p.2))

theorem pick_avg (hp : fuel p) (hv : v ∈ unit) (r : ℕ) (F : Pair → ℝ) :
    (∫ u, score r pick (p,u,v)*F (scatter (p,u,v)).1 ∂coin) = F p := by
  have k : firstBin p r < width p r := by unfold width count firstBin;omega
  have h (c : Code) (q : patch c p) (e : c.r = r) (l : c.k ≠ firstBin p r) : pick c = 0 := by
    rw [firstBin,← e,q.mesh_eq,q.cells.2.2.1] at l
    exact ite_eq_right l.symm
  rw [score_one hp hv k h]
  let c := address p r (firstBin p r)
  have id : c.j = c.k := rfl
  change pick c * F (c.hit p) = _
  simp [pick,id,Code.hit,Code.d,delta]


def reflect (r : ℕ) (p : Pair) := (address p r (lastBin p r)).hit p

theorem mirror_avg (hp : fuel p) (hv : v ∈ unit) (r : ℕ) (F : Pair → ℝ) :
    (∫ u, score r mirror (p,u,v)*F (scatter (p,u,v)).1 ∂coin) = F (reflect r p) := by
  have k : lastBin p r < width p r := by unfold width count lastBin;omega
  have h (c : Code) (q : patch c p) (e : c.r = r) (l : c.k ≠ lastBin p r) :
      mirror c = 0 := by
    have w := q.cells.2.2.2
    rw [count,q.cells.2.2.1] at w
    rw [lastBin,← e,q.mesh_eq] at l
    exact ite_eq_right (by omega : c.j+c.k+1 ≠ c.N)
  rw [score_one hp hv k h]
  have id : mirror (address p r (lastBin p r)) = 1 := ite_eq_left rfl
  rw [id,one_mul];rfl

theorem reflect_limit (hp : fuel p) :
    Tendsto (fun r => reflect r p) atTop (𝓝 p.swap) := by
  have h := cell_limit (p.1+p.2) hp.1.le
  have k := cell_limit (p.1+p.2) hp.2.1.le
  have g : Tendsto (fun r => (address p r (lastBin p r)).d) atTop (𝓝 (p.1-p.2)) := by
    apply (h.sub k).congr'
    filter_upwards with r
    change _ = (↑(firstBin p r) - (lastBin p r:ℝ))*mesh r (p.1+p.2)
    rw [sub_mul];rfl
  have v := (tendsto_const_nhds (x:=p.1) |>.sub g).prodMk_nhds
    (tendsto_const_nhds (x:=p.2) |>.add g)
  rw [sub_sub_cancel,show p.2+(p.1-p.2) = p.1 by ring] at v
  exact v

end PureHeat.Charges
