/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Pairing

/-!
# Evolution of the averaged log-partition at a fixed dual parameter
-/

open MeasureTheory Set Real Filter
open scoped Topology
open LSV.Interval (Parameter)
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


open LSV.Interval (Controlled NearDiagonal diagonal_increment)

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]

namespace Band
variable (W : Band P ι)

def frozen (Q : ℝ → ProbabilityMeasure ℝ) (s : ℝ) (v : ι → ℝ) :=
  ∫ x, (W.family s).psi v x ∂(Q s : Measure ℝ)

def frozenRate (Q : ℝ → ProbabilityMeasure ℝ) (s : ℝ) (v : ι → ℝ) :=
  d.priceAverage Q (fun x => W.spatial (s,v,x)) s +
    ∫ x, W.temporal (s,v,x) ∂(Q s : Measure ℝ)

theorem time_increment (hc : Controlled W.temporal) (v : ι → ℝ) (ν : ProbabilityMeasure ℝ)
    {s t : ℝ} (hs : s ∈ Icc W.τ d.T) (ht : t ∈ Icc W.τ d.T) (hst : s ≤ t) :
    (∫ x, (W.family t).psi v x ∂(ν : Measure ℝ)) -
      (∫ x, (W.family s).psi v x ∂(ν : Measure ℝ)) =
    ∫ r in Ioc s t, ∫ x, W.temporal (r,v,x) ∂(ν : Measure ℝ) := by
  let g := fun r x => W.temporal (r,v,x)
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
    ← integral_sub ((W.family t).integrable_psi v (ν : Measure ℝ)) ((W.family s).integrable_psi v (ν : Measure ℝ))]
  exact integral_congr_ae (ae_of_all _ fun x => W.psi_increment v x hs ht hst)

variable (Z : Coupling d μ Ω) (A : Target d) (eq : PriceEquation d.a d.T Z.Q)

include A eq in

theorem frozenRate_integrable (hc : Controlled W.temporal) (hg : Controlled W.spatial)
    {v : ℝ → ι → ℝ} (hv : Continuous v) :
    IntegrableOn (fun s => W.frozenRate Z.Q s (v s)) (Icc W.τ d.T) := by
  have hi := weighted_integrable A Z.Q hg W.hτ.1.le eq.1 continuous_id hv
  have hh := Z.path_average hc continuous_id continuous_id hv
  exact hi.add hh.continuousOn.integrableOn_Icc

include A in
theorem frozenRate_diagonal (hc : Controlled W.temporal) (hg : Controlled W.spatial)
    {v : ℝ → ι → ℝ} (hv : Continuous v) :
    NearDiagonal (fun s u => W.frozenRate Z.Q s (v u)) W.τ d.T := by
  have hs := weighted_diagonal A Z.Q hg W.hτ.1.le continuous_fst (hv.comp continuous_snd)
  have ht : NearDiagonal (fun s u => ∫ x, W.temporal (s,v u,x) ∂(Z.Q s : Measure ℝ)) W.τ d.T :=
    NearDiagonal.of_continuous (Z.path_average hc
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

include A eq in
theorem frozen_increment (φ : ι → smoothCompactTests)
    (hφ : W.A.test = fun i => boundedTest (φ i)) (v : ι → ℝ) :
    ∀ t ∈ Icc W.τ d.T, W.frozen Z.Q t v - W.frozen Z.Q W.τ v =
      ∫ s in Ioc W.τ t, W.frozenRate Z.Q s v := by
  obtain ⟨hc,hg⟩ := W.control φ hφ
  let F (t s : ℝ) := ∫ x, (W.family s).psi v x ∂(Z.Q t : Measure ℝ)
  let G (r s : ℝ) := d.priceAverage Z.Q (fun x => W.spatial (s,v,x)) r
  let H (r t : ℝ) := ∫ x, W.temporal (r,v,x) ∂(Z.Q t : Measure ℝ)
  have hG := weighted_diagonal A Z.Q hg W.hτ.1.le continuous_snd (continuous_const (y := v))
  have hH : Continuous (Function.uncurry H) :=
    Z.path_average hc continuous_fst continuous_snd continuous_const
  refine diagonal_increment W.hτ.2 F G H ?_
    (W.frozenRate_integrable Z A eq hc hg (v := fun _ => v) continuous_const) hG
    (NearDiagonal.of_continuous hH) ?_ ?_
  · intro u _
    have hi := weighted_integrable A Z.Q hg W.hτ.1.le
      eq.1 (continuous_const (y := u)) (continuous_const (y := v))
    exact ⟨hi,(hH.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc⟩
  · intro s hs t ht hst
    exact ((W.family s).scalar_increment φ hφ v A eq).2
      s ⟨W.hτ.1.le.trans hs.1,hs.2⟩ t ⟨W.hτ.1.le.trans ht.1,ht.2⟩ hst
  · intro s hs t ht hst
    exact W.time_increment hc v (Z.Q t) hs ht hst

end Band
end
end LSV.Calibration.V5
