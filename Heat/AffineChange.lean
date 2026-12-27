module

public import Heat.ChartCover

/-! Reciprocal internal dilations and translations in the full space. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat.Mechanics


open PureHeat.Lattice Clock Circuit Classical Band
open Charges (Gas Wire Lift Box)
variable {d : ℕ} {l : Size d} {r s t u w v T : ℝ}
  {i j : SitesOf l} {e f : Wire l} {S : Set (Wire l)} {a : SitesOf l → ℝ}

variable {x y z : Frame l} {ξ : Gas l}

open Gate
variable {F : Gate.State → Gate.State} {q : Gate.State}

def scalePair (b : ℝ) (p : Gate.Pair) := (p.1/b,b*p.2)

def stretchGate (b : ℝ) (z : Gate.State) : Gate.State :=
  (z.1,scalePair b z.2)

def stretch (h : Wire l → ℝ) (ξ : Gas l) : Gas l :=
  (ξ.1,(fun e => ξ.2.1 e / h e),fun e => h e * ξ.2.2 e)

def frameMap (h : Wire l → ℝ) (x : Frame l) : Frame l := replaceGas x (stretch h x.2.1)

def mat (h : Wire l → ℝ) : Frame l →L[ℝ] Frame l :=
  LinearMap.toContinuousLinearMap
    (show Frame l →ₗ[ℝ] Frame l from
      { toFun := frameMap h
        map_add' := by
          intro x y
          ext <;> simp [frameMap,replaceGas,stretch,add_div,mul_add]
        map_smul' := by
          intro t x
          ext <;> simp [frameMap,replaceGas,stretch] <;> ring })

theorem preserves {h : Wire l → ℝ} (p : ∀ e, 0 < h e) (x y : Frame l) :
    form (mat h x) (mat h y) = form x y := by
  change form (frameMap h x) (frameMap h y) = _
  simp only [frameMap,replaceGas,stretch,form]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  have := p i
  unfold skew
  field_simp

def simpleAt (F : Gate.State → Gate.State) (q : Gate.State) :=
  ∃ b > 0, ∀ᶠ z in 𝓝 q, F z = F q + stretchGate b (z-q)

theorem direct (p : regular q) : simpleAt scatter q := by
  obtain ⟨c,h⟩ := p
  refine ⟨c.len,(patch.width h.1).1,?_⟩
  filter_upwards [(tile_open c).mem_nhds h] with z k
  rw [scatter_tile k,scatter_tile h]
  ext <;> simp [Code.act,Code.hit,Code.tape,stretchGate,scalePair] <;> ring

theorem inverse (p : regular (Gate.flip q)) : simpleAt backward q := by
  obtain ⟨b,h,g⟩ := direct p
  have k : Continuous Gate.flip := by unfold Gate.flip;fun_prop
  refine ⟨b⁻¹,by positivity,?_⟩
  filter_upwards [k.continuousAt.eventually g] with z p
  rw [backward,backward,p]
  ext <;> simp [stretchGate,scalePair,Gate.flip,div_eq_mul_inv] <;> ring

theorem getAffine (h : Wire l → ℝ) (ξ η : Gas l) (e : Wire l) :
    loadGate e (stretch h (ξ-η)) = stretchGate (h e) (loadGate e ξ - loadGate e η) := rfl

theorem getAdd (ξ η : Gas l) (e : Wire l) :
    loadGate e (ξ+η) = loadGate e ξ + loadGate e η := rfl


def linearNear (S : Set (Wire l)) (F : Gate.State → Gate.State) (ξ : Gas l) :=
  ∀ e ∈ S, simpleAt F (loadGate e ξ)

theorem affine_tapes (p : linearNear S F ξ) :
    ∃ h : Wire l → ℝ, (∀ e, 0 < h e) ∧ (∀ e ∉ S, h e = 1) ∧
      ∀ᶠ η in 𝓝 ξ, ∀ e ∈ S, F (loadGate e η) =
        F (loadGate e ξ) + loadGate e (stretch h (η-ξ)) := by
  have k (e : Wire l) : ∃ a > 0, (e ∉ S → a = 1) ∧
      ∀ᶠ η in 𝓝 ξ, e ∈ S → F (loadGate e η) =
        F (loadGate e ξ) + stretchGate a (loadGate e η - loadGate e ξ) := by
    by_cases b : e ∈ S
    · obtain ⟨a,m,r⟩ := p e b
      refine ⟨a,m,fun h => (h b).elim,?_⟩
      exact ((gate_cont e).continuousAt.eventually r).mono fun _ g _ => g
    exact ⟨1,zero_lt_one,fun _ => rfl,Eventually.of_forall fun _ h => (b h).elim⟩
  choose h u v r using k
  exact ⟨h,u,v,eventually_all.mpr r⟩

theorem affine_gas (p : linearNear S F ξ) (m : (wiring (geometry l)).Matching S) :
    let K := (wiring (geometry l)).update S F
    ∃ h : Wire l → ℝ, (∀ e, 0 < h e) ∧
      ∀ᶠ η in 𝓝 ξ, K η = K ξ + stretch h (η-ξ) := by
  obtain ⟨h,o,g,r⟩ := affine_tapes p
  refine ⟨h,o,?_⟩
  filter_upwards [r] with η a
  apply Wiring.update_eq
  · intro e he
    exact (congrArg (· + loadGate e (stretch h (η-ξ))) (m.get_update ξ F he)).trans (a e he).symm
  · intro i hi
    simp only [Prod.fst_add,Pi.add_apply,Wiring.off_src ξ F hi,stretch,Prod.fst_sub,Pi.sub_apply]
    ring
  · intro i hi
    simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply,Wiring.off_dst ξ F hi,stretch,Prod.snd_sub,
      Prod.fst_sub,Pi.sub_apply]
    ring
  · intro e he; simp [Wiring.update,stretch,he,g e he]
  · intro e he; simp [Wiring.update,stretch,he,g e he]

end PureHeat.Mechanics
