/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Band

/-!
# Partition increments at fixed dual variable for a moving price law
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

open LSV.Interval (Controlled NearDiagonal diagonal_increment)
open V5 (weighted_integrable weighted_diagonal)
variable (τ : J.D.Time)

def frozen (Q : ℝ → ProbabilityMeasure ℝ) (s : ℝ) (v : ι → ℝ) :=
  ∫ x, (J.A.slice (J.temp τ s,v,x)).psi ∂(Q s : Measure ℝ)

def frozenRate (Q : ℝ → ProbabilityMeasure ℝ) (s : ℝ) (v : ι → ℝ) :=
  (J.D.data J.A.P).priceAverage Q (fun x => J.spatial τ (s,v,x)) s +
    ∫ x, J.temporal τ (s,v,x) ∂(Q s : Measure ℝ)

theorem time_increment (hc : Controlled (J.temporal τ)) (v : ι → ℝ) (ν : ProbabilityMeasure ℝ)
    {s t : ℝ} (hs : s ∈ Icc τ.val J.D.T) (ht : t ∈ Icc τ.val J.D.T) (hst : s ≤ t) :
    (∫ x, (J.A.slice (J.temp τ t,v,x)).psi ∂(ν : Measure ℝ)) -
      (∫ x, (J.A.slice (J.temp τ s,v,x)).psi ∂(ν : Measure ℝ)) =
    ∫ r in Ioc s t, ∫ x, J.temporal τ (r,v,x) ∂(ν : Measure ℝ) := by
  let g := fun r x => J.temporal τ (r,v,x)
  have hm : Continuous (Function.uncurry g) :=
    hc.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  obtain ⟨C,h⟩ := hc.bound (isCompact_Icc (a := s) (b := t)) continuous_id
    (continuous_const (y := v))
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc s t)).prod (ν : Measure ℝ)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    have hh : ∀ᵐ r ∂volume.restrict (Ioc s t), r ∈ Ioc s t := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with w hw
    exact h _ ⟨hw.1.le,hw.2⟩ _
  rw [integral_integral_swap hi,
    ← integral_sub (J.A.psi_integrable ν (J.temp τ t) v) (J.A.psi_integrable ν (J.temp τ s) v)]
  exact integral_congr_ae (ae_of_all _ fun x => J.psi_increment τ v x hs ht hst)

variable (eq : V5.PriceEquation J.D.a J.D.T J.Z.Q)

include eq in

theorem frozenRate_integrable (hc : Controlled (J.temporal τ)) (hg : Controlled (J.spatial τ))
    {v : ℝ → ι → ℝ} (hv : Continuous v) :
    IntegrableOn (fun s => J.frozenRate τ J.Z.Q s (v s)) (Icc τ.val J.D.T) := by
  have hi := weighted_integrable (J.D.target J.A.P) J.Z.Q hg τ.2.1.le eq.1 continuous_id hv
  have hh := J.Z.path_average hc continuous_id continuous_id hv
  exact hi.add hh.continuousOn.integrableOn_Icc


theorem frozenRate_diagonal (hc : Controlled (J.temporal τ)) (hg : Controlled (J.spatial τ))
    {v : ℝ → ι → ℝ} (hv : Continuous v) :
    NearDiagonal (fun s u => J.frozenRate τ J.Z.Q s (v u)) τ.val J.D.T := by
  have hs := weighted_diagonal (J.D.target J.A.P) J.Z.Q hg τ.2.1.le continuous_fst (hv.comp continuous_snd)
  have ht : NearDiagonal (fun s u => ∫ x, J.temporal τ (s,v u,x) ∂(J.Z.Q s : Measure ℝ)) τ.val J.D.T :=
    NearDiagonal.of_continuous (J.Z.path_average hc
      continuous_fst continuous_fst (hv.comp continuous_snd))
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hs (ε/2) (half_pos hε)
  obtain ⟨ρ,hρ,hr⟩ := ht (ε/2) (half_pos hε)
  refine ⟨min δ ρ,lt_min hδ hρ,fun s h u hu hh => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  unfold frozenRate
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hd s h u hu h₁) (hr s h u hu h₂)).trans_eq
    (add_halves ε))

include eq in
theorem frozen_increment (v : ι → ℝ) :
    ∀ t ∈ Icc τ.val J.D.T, J.frozen τ J.Z.Q t v - J.frozen τ J.Z.Q τ.val v =
      ∫ s in Ioc τ.val t, J.frozenRate τ J.Z.Q s v := by
  obtain ⟨hc,hg⟩ := J.control τ
  let F (t s : ℝ) := ∫ x, (J.A.slice (J.temp τ s,v,x)).psi ∂(J.Z.Q t : Measure ℝ)
  let G (r s : ℝ) := (J.D.data J.A.P).priceAverage J.Z.Q (fun x => J.spatial τ (s,v,x)) r
  let H (r t : ℝ) := ∫ x, J.temporal τ (r,v,x) ∂(J.Z.Q t : Measure ℝ)
  have hG := weighted_diagonal (J.D.target J.A.P) J.Z.Q hg τ.2.1.le continuous_snd (continuous_const (y := v))
  have hH : Continuous (Function.uncurry H) :=
    J.Z.path_average hc continuous_fst continuous_snd continuous_const
  refine diagonal_increment τ.2.2 F G H ?_
    (J.frozenRate_integrable τ eq hc hg (v := fun _ => v) continuous_const) hG
    (NearDiagonal.of_continuous hH) ?_ ?_
  · intro u _
    have hi := weighted_integrable (J.D.target J.A.P) J.Z.Q hg τ.2.1.le
      eq.1 (continuous_const (y := u)) (continuous_const (y := v))
    exact ⟨hi,(hH.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc⟩
  · intro s hs t ht hst
    exact (J.A.scalar_increment (J.temp τ s) v (J.D.target J.A.P) eq).2
      s ⟨τ.2.1.le.trans hs.1,hs.2⟩ t ⟨τ.2.1.le.trans ht.1,ht.2⟩ hst
  · intro s hs t ht hst
    exact J.time_increment τ hc v (J.Z.Q t) hs ht hst

end Scheme

end
end LSV.Calibration.CIR
