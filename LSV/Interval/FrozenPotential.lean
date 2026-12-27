/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.RateAverages
import LSV.Interval.ScalarConstruction
import LSV.Interval.EnergyEvolution

/-!
# Evolution of the averaged log-partition at fixed parameter

First move the price law with the potential frozen. Next move the
potential with the price law frozen. The diagonal rule justifies the
combination, including both endpoints of the window. All rates are
explicit functions of the finite family and the same scalar law.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

namespace Window
variable (W : Window P ι)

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
    ← integral_sub ((W.family t).psi_integrable ν v) ((W.family s).psi_integrable ν v)]
  exact integral_congr_ae (ae_of_all _ fun x => W.psi_increment v x hs ht hst)

variable (Z : ScalarRealization A μ)

theorem frozenRate_integrable (hc : Controlled W.temporal) (hg : Controlled W.spatial)
    {v : ℝ → ι → ℝ} (hv : Continuous v) :
    IntegrableOn (fun s => W.frozenRate Z.Q s (v s)) (Icc W.τ d.T) := by
  have hi := hg.weighted_integrable A Z.Q W.hτ.1.le Z.equation.1 continuous_id hv
  have hh := hc.path_average d.T_pos.le Z.ν continuous_id continuous_id hv
  exact hi.add hh.continuousOn.integrableOn_Icc

theorem frozenRate_diagonal (hc : Controlled W.temporal) (hg : Controlled W.spatial)
    {v : ℝ → ι → ℝ} (hv : Continuous v) :
    NearDiagonal (fun s u => W.frozenRate Z.Q s (v u)) W.τ d.T := by
  have hs := hg.weighted_diagonal A Z.Q W.hτ.1.le continuous_fst (hv.comp continuous_snd)
  have ht : NearDiagonal (fun s u => ∫ x, W.temporal (s,v u,x) ∂(Z.Q s : Measure ℝ)) W.τ d.T :=
    NearDiagonal.of_continuous (hc.path_average d.T_pos.le Z.ν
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

theorem frozen_increment (φ : ι → InteriorTest d)
    (hφ : W.test = fun i => (φ i).bounded) (v : ι → ℝ) :
    ∀ t ∈ Icc W.τ d.T, W.frozen Z.Q t v - W.frozen Z.Q W.τ v =
      ∫ s in Ioc W.τ t, W.frozenRate Z.Q s v := by
  obtain ⟨hc,hg⟩ := W.control φ hφ
  let F (t s : ℝ) := ∫ x, (W.family s).psi v x ∂(Z.Q t : Measure ℝ)
  let G (r s : ℝ) := d.priceAverage Z.Q (fun x => W.spatial (s,v,x)) r
  let H (r t : ℝ) := ∫ x, W.temporal (r,v,x) ∂(Z.Q t : Measure ℝ)
  have hG := hg.weighted_diagonal A Z.Q W.hτ.1.le continuous_snd (continuous_const (y := v))
  have hH : Continuous (Function.uncurry H) :=
    hc.path_average d.T_pos.le Z.ν continuous_fst continuous_snd continuous_const
  refine diagonal_increment W.hτ.2 F G H ?_
    (W.frozenRate_integrable Z hc hg (v := fun _ => v) continuous_const) hG
    (NearDiagonal.of_continuous hH) ?_ ?_
  · intro u _
    have hi := hg.weighted_integrable A Z.Q W.hτ.1.le
      Z.equation.1 (continuous_const (y := u)) (continuous_const (y := v))
    exact ⟨hi,(hH.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc⟩
  · intro s hs t ht hst
    exact ((W.family s).scalar_increment φ hφ v A Z.equation).2
      s ⟨W.hτ.1.le.trans hs.1,hs.2⟩ t ⟨W.hτ.1.le.trans ht.1,ht.2⟩ hst
  · intro s hs t ht hst
    exact W.time_increment hc v (Z.Q t) hs ht hst

end Window
end
end LSV.Interval
