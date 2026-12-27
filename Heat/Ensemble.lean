module

public import Heat.Safe

/-! Infinite products on a fixed angular section. Countable intersections, no time cutoff. -/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory
namespace PureHeat

open Gate

instance (E : Type*) : IsProbabilityMeasure (stream E) := by unfold stream; infer_instance

variable {X E : Type*} {T : X → ℝ}

theorem prob_momenta (ht : ∀ i, 0 < T i) : IsProbabilityMeasure (momenta T) := by
  have : ∀ i, IsProbabilityMeasure (law (T i)) := fun i => prob (ht i)
  unfold momenta; infer_instance

theorem prob_section (E : Type*) (ht : ∀ i, 0 < T i) :
    IsProbabilityMeasure (sectionLaw E T) := by
  have := prob_momenta ht
  unfold sectionLaw; infer_instance

theorem stream_eval (e : E) : MeasurePreserving (fun u => u e) (stream E) coin :=
  measurePreserving_eval_infinitePi _ e

theorem mom_eval (ht : ∀ i, 0 < T i) (i j : X) :
    MeasurePreserving (fun p => (p.1 i,p.2 j)) (momenta T) ((law (T i)).prod (law (T j))) := by
  have : ∀ i, IsProbabilityMeasure (law (T i)) := fun i => prob (ht i)
  exact (measurePreserving_eval_infinitePi (fun i => law (T i)) i).prod
    (measurePreserving_eval_infinitePi (fun i => law (T i)) j)

theorem edge_eval (w : Wiring X E) (e : E) {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (fun s => w.get s e) (sectionLaw E (fun _ => t)) (joint t) := by
  have := prob_momenta (X := X) (T := fun _ => t) (fun _ => ht)
  exact (mom_eval (fun _ => ht) (w.src e) (w.dst e)).prod ((stream_eval e).prod (stream_eval e))

theorem ae_ready [Countable E] : ∀ᵐ u ∂stream E, ∀ e, ready (u e) :=
  ae_all_iff.mpr fun e => (stream_eval e).quasiMeasurePreserving.ae ae_seed

theorem ae_dry [Countable X] (ht : ∀ i, 0 < T i) : ∀ᵐ p ∂momenta T, dry p := by
  unfold dry
  refine ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => ?_)
  apply (mom_eval ht i j).quasiMeasurePreserving.ae (p := fuel)
  have := prob (ht i)
  have := prob (ht j)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_positive (T i)),
    Measure.quasiMeasurePreserving_snd.ae (ae_positive (T j)),
    Measure.quasiMeasurePreserving_fst.ae (ae_irr (μ := law (T i))),
    Measure.quasiMeasurePreserving_snd.ae (ae_irr (μ := law (T j))),ae_irr_add] with q a b c d e
  exact ⟨a,b,c,d,e⟩

theorem ae_safe [Countable X] [Countable E] (ht : ∀ i, 0 < T i) :
    ∀ᵐ s ∂sectionLaw E T, safe s := by
  have := prob_momenta ht
  have h : ∀ᵐ q ∂(stream E).prod (stream E), (∀ e, ready (q.1 e)) ∧ ∀ e, ready (q.2 e) :=
    (Measure.quasiMeasurePreserving_fst.ae ae_ready).and
      (Measure.quasiMeasurePreserving_snd.ae ae_ready)
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_dry ht)).and
    (Measure.quasiMeasurePreserving_snd.ae h)

end PureHeat
