/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Field
import LSV.Calibration.CIR.Trial

/-!
# Integral moment equation and continuation on balls
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
open LSV.Interval.Direct (clip_bound clip_lip)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

def rate (t : ℝ) (v : ι → ℝ) :=
  if ht : t ∈ Ioc 0 J.D.T then J.field (⟨t,ht⟩,v) else 0

def Solves (m : ℝ → ι → ℝ) (b : ℝ) : Prop :=
  IntegrableOn (fun s => J.rate s (m s)) (Icc 0 b) ∧
  ∀ t ∈ Icc 0 b, m t = J.A.initial μ + ∫ s in Ioc 0 t, J.rate s (m s)

def energy (u : ℝ → ι → ℝ) (t : J.D.Time) :=
  J.A.dual (J.Z.Q t) (J.D.temp J.m t) J.ε (u t) (J.θ (t,u t))

theorem clipped {R : ℝ} (hR : 0 ≤ R) :
    ∃ m : ℝ → ι → ℝ, Continuous m ∧ m 0 = J.A.initial μ ∧
      ∀ b ∈ Icc 0 J.D.T, (∀ t ∈ Icc 0 b, ‖m t‖ ≤ R) → J.Solves m b := by
  obtain ⟨C,hC,h⟩ := J.bounded R
  let G (t : ℝ) (v : ι → ℝ) := J.rate t (Interval.Direct.clip R v)
  have hb (t : ℝ) (v : ι → ℝ) : ‖G t v‖ ≤ C := by
    unfold G rate
    split
    · exact h _ (clip_bound hR v)
    rwa [norm_zero]
  have hi (u : ℝ → ι → ℝ) (hu : Continuous u) :
      IntegrableOn (fun s => G s (u s)) (Icc 0 J.D.T) := by
    have hm : Measurable (fun s : Ioc (0:ℝ) J.D.T => J.field (s,Interval.Direct.clip R (u s))) :=
      (J.measurable).comp (measurable_id.prodMk
        (((clip_lip R).continuous.comp (hu.comp continuous_subtype_val)).measurable))
    have hm' : Measurable (fun s => G s (u s)) :=
      hm.dite (measurable_const (a := (0 : ι → ℝ))) measurableSet_Ioc
    exact Integrable.of_bound hm'.aestronglyMeasurable C (ae_of_all _ fun _ => hb _ _)
  have hc (t : ℝ) (ht : t ∈ Ioc 0 J.D.T) : Continuous (G t) := by
    simp only [G,rate,ht,dite_true]
    exact (J.continuous_at ⟨t,ht⟩).comp (clip_lip R).continuous
  obtain ⟨m,hm,h₀,hi',he⟩ := V5.bounded_evolution J.D.pos.le (J.A.initial μ) G hC hb hi hc
  refine ⟨m,hm,h₀,fun b hb' hmb => ?_⟩
  have heq : EqOn (fun t => G t (m t)) (fun t => J.rate t (m t)) (Icc 0 b) :=
    fun t ht => congrArg (J.rate t) (Interval.Direct.clip_eq (hmb t ht))
  refine ⟨(hi'.mono_set (Icc_subset_Icc_right hb'.2)).congr_fun heq measurableSet_Icc,
    fun t ht => ?_⟩
  rw [he _ (Icc_subset_Icc_right hb'.2 ht)]
  exact congrArg (J.A.initial μ + ·) (setIntegral_congr_fun measurableSet_Ioc
    (heq.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))))

end Scheme

end
end LSV.Calibration.CIR
