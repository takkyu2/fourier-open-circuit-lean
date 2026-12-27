module

public import Heat.SampleBox

/-! Read exactly the same coordinates at every site once the fixed patch fits. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Charges

open PureHeat.Lattice Clock Circuit Classical Gate Stats
open PureHeat.PL
open PureHeat.Spatial (Place dial mark dial_mp index index_inj backLink back_inj
  restrictGas stream_inj)
variable {d : ℕ} {l : Size d} {T B C δ ε : ℝ} {J : Finset (Sites d)} {i : SitesOf l}
  {a : Lift l} {r : ℝ} {F G : Reading J → ℝ}

def Fits (J : Finset (Sites d)) (l : Size d) :=
  ∀ v ∈ J, reprSite l (reduce l v) = v

theorem fits_large (J : Finset (Sites d)) : ∀ᶠ l in volumes d, Fits J l := by
  apply J.eventually_all.mpr
  intro v _
  obtain ⟨B,k⟩ := (Set.finite_range (fun j => |(v j : ℝ)|)).bddAbove
  filter_upwards [eventually_wide d B] with l h
  exact h.exact (fun j => k (Set.mem_range_self j))

theorem sample_eq (u : Fits J l) (i : SitesOf l) (a : Lift l) (z : Auxiliary d) :
    view J i (toBox l i (a,z)) = sampleView J (relativeTo l i a.1) z := by
  have h (v : Sites d) (k : v ∈ J) : index (watch l i) (recenter l i v) = v := by
    change reprSite l (reduce l v+i-i) = v
    rw [add_sub_cancel_right,u v k]
  ext1 w
  rcases w with _ | (⟨v,j⟩ | (⟨v,j⟩ | (⟨b,p⟩ | ⟨c,p⟩)))
  · simp only [view,toBox,dial_site,sampleView]
  · simp only [view,toBox,sampleView,dial,rotate,reset,relative_move]
  · exact congrArg (fun y => fenced (z.2.1 y j)) (h _ v.2)
  · have q := h _ (mem_product.mp p).2
    simp only [view,toBox,sampleView,value,Stats.pick,loc,Reply.projectPort,restrictGas,
      Function.comp_def,q]
  · have q := h _ (mem_product.mp (mem_product.mp p).2).1
    simp only [view,toBox,sampleView]
    cases e : c.1 <;> simp [seed,face,turn,Prod.swap,restrictGas,line,project,Function.comp_def,backLink,q]

end PureHeat.Charges
