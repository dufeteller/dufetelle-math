/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Envelope
import LSV.Calibration.CIR.Supply
import LSV.Calibration.CIR.Global

/-!
# Energy increments for the reconstructed process, before splitting the potential
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

variable (u : ℝ → ι → ℝ)

def dualPath (s : J.D.Time) := J.θ (s,u s)

def heat (s : J.D.Time) :=
  (J.m : ℝ)*s.val^(J.m-1) * J.A.E (J.Z.Q s) (J.D.temp J.m s) (J.dualPath u s)

def flux (s : J.D.Time) :=
  J.heat u s + ∫ x, J.A.net J.D J.m (s,J.dualPath u s,x) ∂(J.Z.Q s : Measure ℝ)

def extend (f : J.D.Time → ℝ) (s : ℝ) :=
  if h : s ∈ Ioc 0 J.D.T then f ⟨s,h⟩ else 0

theorem envelope_eq (τ : J.D.Time) {s : ℝ} (hs : s ∈ Icc τ.val J.D.T) :
    J.envelopeRate τ u s = J.extend (J.flux u) s := by
  have hp : s ∈ Ioc 0 J.D.T := ⟨τ.2.1.trans_le hs.1,hs.2⟩
  let t : J.D.Time := ⟨s,hp⟩
  let v := J.dualPath u t
  have hd : J.date τ s = t := Subtype.ext (J.time_eq τ hs)
  have he : J.optimizer τ u s = v := by rw [optimizer,hd]; rfl
  have ht : J.temp τ s = J.D.temp J.m t := by rw [temp,hd]
  simp only [envelopeRate,he,extend,rate,hp,dite_true]
  change (∑ i, v i * J.field (t,u t) i) - J.frozenRate τ J.Z.Q s v =
    J.heat u t + ∫ x, J.A.net J.D J.m (t,v,x) ∂(J.Z.Q t : Measure ℝ)
  rw [(J.A.average_net J.D J.m (J.Z.Q t) t v).2]
  unfold frozenRate spatial temporal tempRate V5.Data.priceAverage
  simp only [ht,J.time_eq τ hs,neg_mul,integral_neg,integral_const_mul]
  change (∑ i, v i * J.field (t,u t) i) -
      ((∫ x, J.D.a (t,x)/2 * J.A.difference (J.D.temp J.m t) v x ∂(J.Z.Q t : Measure ℝ)) +
        -(J.heat u t)) = J.heat u t + ((∑ i, v i * J.field (t,u t) i) - _)
  ring

theorem balance (eq : V5.PriceEquation J.D.a J.D.T J.Z.Q)
    (hu : Continuous u) (hs : J.Solves u J.D.T)
    (τ t : J.D.Time) (hle : τ.val ≤ t.val) :
    IntegrableOn (J.extend (J.flux u)) (Icc τ.val t.val) ∧
    J.energy u t - J.energy u τ =
      ∫ s in Ioc τ.val t.val, J.extend (J.flux u) s := by
  have hb : t.val ∈ Icc τ.val J.D.T := ⟨hle,t.2.2⟩
  have hs' : J.Solves u t.val :=
    ⟨hs.1.mono_set (Icc_subset_Icc_right t.2.2),fun s h => hs.2 _ (Icc_subset_Icc_right t.2.2 h)⟩
  obtain ⟨hi,he⟩ := J.evolution τ eq hu hb hs'
  have heq : EqOn (J.envelopeRate τ u) (J.extend (J.flux u)) (Icc τ.val t.val) :=
    fun s h => J.envelope_eq u τ (Icc_subset_Icc_right t.2.2 h)
  rw [show J.date τ t.val = t from Subtype.ext (J.time_eq τ hb),
    setIntegral_congr_fun measurableSet_Ioc (heq.mono Ioc_subset_Icc_self)] at he
  exact ⟨hi.congr_fun heq measurableSet_Icc,he⟩

end Scheme

end
end LSV.Calibration.CIR
