module

public import Heat.Mate

/-! The physical fractions are constant across each pair of the matching. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Response


open Stats Circuit Clock Gibbs PureHeat.Lattice Classical
variable {X E : Type*} {d : ℕ} {b : Moves X d} {a : X → ℝ}
  {u v t r z : ℝ} {p q : ℝ → Coeff X}

open Band

def fraction (b : Moves X d) (a : X → ℝ) (t : ℝ) :=
  shade (wiring b) (inside a d t) (part a t)

theorem fraction_range (hd : dimensions d) (ha : short b a) (t : ℝ) (i : Port X) :
    fraction b a t i ∈ Set.Icc (0:ℝ) 1 := by
  unfold fraction shade
  split
  · exact part_range hd ha t _
  · exact ⟨le_rfl,zero_le_one⟩

theorem matching (hd : dimensions d) (ha : short b a) (t : ℝ) :
    (wiring b).Matching (inside a d t) :=
  (ha.spacing hd).active_matching (eps_step t)

theorem fraction_eq (hd : dimensions d) (ha : short b a) (t : ℝ) (i : Port X)
    (s : PhaseSpace X d) :
    component b a i.1 i.2 t s =
      (1-fraction b a t i)*value i (front b a t s) +
        fraction b a t i*value i (back b a t s) := by
  rcases port_cases (wiring b) (inside a d t) i with h|⟨e,k,p,rfl⟩
  · have g : ¬Wiring.onPort (endAt b i.1) (inside a d t) i.2 := by
      rintro ⟨e,k,f⟩
      exact h e k i.1 (by rw [node_eq,f])
    simp only [fraction,shade_off h,value_port,(side_clear hd ha g s).1,
      (clear_ports hd ha g s).1,sub_zero,one_mul,zero_mul,add_zero]
  · rw [fraction,shade_on (matching hd ha t) k,node_eq,value_port,value_port]
    exact (side_band hd ha k p s).1

theorem mate_adj (b : Moves X d) (a : X → ℝ) (t : ℝ) (i : Port X) :
    Adj b i.2 (mate (wiring b) (inside a d t) i).2 := by
  unfold mate
  split
  · rename_i h
    obtain ⟨p,e⟩ := dual_node h.choose_spec.2
    have c := edge_adj b h.choose p (!i.1)
    rw [node_eq]
    exact (show i.2 = endAt b p h.choose from congrArg Prod.snd
      (e.trans (node_eq ..))).symm ▸ c
  · exact .inl rfl

def observing (b : Moves X d) (a : X → ℝ) (u t : ℝ) (i : Port X) (s : PhaseSpace X d) :=
  component b a i.1 i.2 t (mesh b a u t s)

theorem observed (hd : dimensions d) (ha : short b a) (u t : ℝ) (i : Port X) (s : PhaseSpace X d) :
    observing b a u t i s =
      (1-fraction b a t i)*value i (mesh b a u (t-eps) s) +
        fraction b a t i*value i (mesh b a u (t+eps) s) := by
  rw [observing,fraction_eq hd ha t i,front,back]
  simp only [mesh,(ha.spacing hd).via]

end PureHeat.Response
