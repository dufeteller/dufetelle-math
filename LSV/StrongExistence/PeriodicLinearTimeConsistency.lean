/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicLinearEuler
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The time-cell freezing error vanishes after division by the cell
length, with only the classical time and spatial jets. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2400000

noncomputable section

namespace LSV

/-- An adjoint assembled from continuous spatial derivatives also has
continuous values in the separate time and mesh parameters. -/
theorem continuousOn_spatialAdjoint_of_spatialDerivatives
    {P : Type*} [TopologicalSpace P] {K : Set P}
    (b : Fin 2 → P × (ℝ × ℝ) → ℝ) (a : Fin 3 → P × (ℝ × ℝ) → ℝ)
    (p : P × (ℝ × ℝ) → ℝ)
    (hb : ∀ i, ContinuousSpatialDerivatives (b i) K)
    (ha : ∀ i, ContinuousSpatialDerivatives (a i) K)
    (hp : ContinuousSpatialDerivatives p K) :
    ContinuousOn (fun w : P × (ℝ × ℝ) =>
      spatialAdjointDensity (fun i z => b i (w.1,z)) (fun i z => a i (w.1,z)) (fun z => p (w.1,z)) w.2)
      (K ×ˢ univ) := by
  let S := K ×ˢ (univ : Set (ℝ × ℝ))
  have hfirst (F : P × (ℝ × ℝ) → ℝ) (H : ContinuousSpatialDerivatives F K) (v : ℝ × ℝ) :
      ContinuousOn (fun z : P × (ℝ × ℝ) => spatialDirectionalPartial v (fun x => F (z.1,x)) z.2) S :=
    (continuous_eval_const v).comp_continuousOn H.first
  have hsecond (F : P × (ℝ × ℝ) → ℝ) (H : ContinuousSpatialDerivatives F K) (u v : ℝ × ℝ) :
      ContinuousOn (fun z : P × (ℝ × ℝ) =>
        spatialDirectionalPartial u (spatialDirectionalPartial v (fun x => F (z.1,x))) z.2) S := by
    have H' := (continuous_eval_const v).comp_continuousOn ((continuous_eval_const u).comp_continuousOn H.second)
    refine H'.congr (fun z hz => ?_)
    exact spatialDirectionalPartial_twice_eq_fderiv _ _ _ _
      (((H.spatial z.1 hz.1).fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).differentiable (by norm_num) z.2)
  have d₀ := hfirst _ ((hb 0).mul hp) (1,0)
  have d₁ := hfirst _ ((hb 1).mul hp) (0,1)
  have a₀ := hsecond _ ((ha 0).mul hp) (1,0) (1,0)
  have a₁ := hsecond _ ((ha 1).mul hp) (0,1) (1,0)
  have a₂ := hsecond _ ((ha 2).mul hp) (0,1) (0,1)
  exact ((((d₀.neg.sub d₁).add (a₀.div_const 2)).add a₁).add (a₂.div_const 2))

namespace ClassicalPeriodicForwardData

variable {d : PlanarCoefficientField} {p pdot : ℝ × (ℝ × ℝ) → ℝ} {T Lx Ly : ℝ}

def frozenCellAdjoint (d : PlanarCoefficientField) (p : ℝ × (ℝ × ℝ) → ℝ)
    (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  spatialAdjointDensity (fun i y => averageDrift d i (w.1,y)) (fun i y => averageCovariance d i (w.1,y))
    (fun z => sourceWeight p (w.1,z)) w.2

def frozenCellCorrection (d : PlanarCoefficientField) (p : ℝ × (ℝ × ℝ) → ℝ)
    (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  spatialAdjointDensity (fun _ _ => 0) (planarDriftSquareCovariance (fun i y => averageDrift d i (w.1,y)))
    (fun z => sourceWeight p (w.1,z)) w.2

variable (D : ClassicalPeriodicForwardData d p pdot T Lx Ly)

include D

theorem frozenCellAdjoint_continuous :
    ContinuousOn (frozenCellAdjoint d p) (cellParameters T ×ˢ univ) :=
  continuousOn_spatialAdjoint_of_spatialDerivatives _ _ _
    (fun i => (D.average_spatial.1 i).reparametrize id continuous_id.continuousOn (fun _ _ => mem_univ _))
    (fun i => (D.average_spatial.2 i).reparametrize id continuous_id.continuousOn (fun _ _ => mem_univ _))
    D.weight_spatial

theorem frozenCellCorrection_continuous :
    ContinuousOn (frozenCellCorrection d p) (cellParameters T ×ˢ univ) := by
  have hB (i : Fin 2) : ContinuousSpatialDerivatives (averageDrift d i) (cellParameters T) :=
    (D.average_spatial.1 i).reparametrize id continuous_id.continuousOn (fun _ _ => mem_univ _)
  let a := fun (i : Fin 3) (w : (ℝ × ℝ) × (ℝ × ℝ)) => planarDriftSquareCovariance (fun j y => averageDrift d j (w.1,y)) i w.2
  have ha (i : Fin 3) : ContinuousSpatialDerivatives (a i) (cellParameters T) := by
    fin_cases i
    · exact (hB 0).mul (hB 0)
    · exact (hB 0).mul (hB 1)
    · exact (hB 1).mul (hB 1)
  exact continuousOn_spatialAdjoint_of_spatialDerivatives _ a _
    (fun _ => ContinuousSpatialDerivatives.of_parameter (fun _ => 0) continuousOn_const)
    ha D.weight_spatial

theorem frozenCellAdjoint_zero (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc 0 T)
    (x : ℝ × ℝ) (hx : x ∈ Icc 0 Lx ×ˢ Icc 0 Ly) :
    frozenCellAdjoint d p ((t,0),x) = pdot (t,x) := by
  have hc : ContinuousOn (fun s => frozenCellAdjoint d p ((s,0),x)) (Icc 0 T) :=
    D.frozenCellAdjoint_continuous.comp ((continuous_id.prodMk continuous_const).prodMk
      continuous_const).continuousOn (fun s hs => ⟨⟨hs,le_rfl,hT.le⟩,mem_univ _⟩)
  have hdot : ContinuousOn (fun s => pdot (s,x)) (Icc 0 T) :=
    D.temporal_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs,hx⟩)
  have he (f : ℝ × (ℝ × ℝ) → ℝ) (s : ℝ) :
      (fun z => continuousCellAverage f ((s,0),z)) = fun z => f (s,z) := by
    funext z
    simp [continuousCellAverage,Measure.real,Real.volume_Icc]
  have h (s : ℝ) (hs : s ∈ Ioo 0 T) : frozenCellAdjoint d p ((s,0),x) = pdot (s,x) := by
    unfold frozenCellAdjoint averageDrift averageCovariance sourceWeight
    have hd : (fun i z => continuousCellAverage (d.drift i) ((s,0),z)) = fun i z => d.drift i (s,z) :=
      funext (fun i => he _ s)
    have hC : (fun i z => continuousCellAverage (d.covariance i) ((s,0),z)) = fun i z => d.covariance i (s,z) :=
      funext (fun i => he _ s)
    rw [hd,hC]
    exact (D.forward s hs x hx).symm
  exact (show EqOn (fun s => frozenCellAdjoint d p ((s,0),x)) (fun s => pdot (s,x)) (Icc 0 T) from
    (show EqOn _ _ (Ioo 0 T) from h).of_subset_closure
      hc hdot Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])) ht

/-- The temporal difference quotient and the averaged adjoint become
uniformly close on the original closed rectangle. -/
theorem cell_temporal_error_uniform (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t h : ℝ, 0 ≤ t → 0 < h → t+h ≤ T → h < η →
      ∀ x ∈ Icc 0 Lx ×ˢ Icc 0 Ly,
        |(p (t+h,x)-p (t,x))/h - frozenCellAdjoint d p ((t,h),x)| ≤ ε := by
  let R := Icc (0:ℝ) Lx ×ˢ Icc (0:ℝ) Ly
  let U := Icc (0:ℝ) T ×ˢ R
  let K := cellParameters T ×ˢ R
  have hU : IsCompact U := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hd := (Metric.uniformContinuousOn_iff (s := U) (f := pdot)).mp
    (hU.uniformContinuousOn_of_continuous D.temporal_continuous)
  have ha := (Metric.uniformContinuousOn_iff (s := K) (f := frozenCellAdjoint d p)).mp
    (hK.uniformContinuousOn_of_continuous (D.frozenCellAdjoint_continuous.mono (fun _ hz => ⟨hz.1,mem_univ _⟩)))
  obtain ⟨δ,hδ,hd⟩ := hd (ε/2) (by linarith)
  obtain ⟨γ,hγ,ha⟩ := ha (ε/2) (by linarith)
  refine ⟨min δ γ,lt_min hδ hγ,?_⟩
  intro t h ht hh htT hreg x hx
  have htI : t ∈ Icc 0 T := ⟨ht,by linarith⟩
  have hhI : h ∈ Icc 0 T := ⟨hh.le,by linarith⟩
  have ht' : Icc t (t+h) ⊆ Icc 0 T := Icc_subset_Icc ht htT
  have hp : ContinuousOn (fun s => p (s,x)) (Icc t (t+h)) :=
    D.density.value.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨ht' hs,mem_univ _⟩)
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun s => p (s,x)) (fun s => pdot (s,x))
    (lt_add_of_pos_right _ hh) hp (fun s hs => D.temporal_derivative s ⟨ht.trans_lt hs.1,hs.2.trans_le htT⟩ x hx)
  rw [add_sub_cancel_left] at he
  have hrI : r ∈ Icc 0 T := ht' (Ioo_subset_Icc_self hr)
  have her : dist (r,x) (t,x) < δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_pos (sub_pos.mpr hr.1),max_lt_iff]
    exact ⟨by linarith [hreg.trans_le (min_le_left δ γ),hr.2],hδ⟩
  have heh : dist ((t,0),x) ((t,h),x) < γ := by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_self,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hh,
      max_lt_iff,max_lt_iff]
    exact ⟨⟨hγ,hreg.trans_le (min_le_right δ γ)⟩,hγ⟩
  have H := hd (r,x) ⟨hrI,hx⟩ (t,x) ⟨htI,hx⟩ her
  have H' := ha ((t,0),x) ⟨⟨htI,le_rfl,hT.le⟩,hx⟩ ((t,h),x) ⟨⟨htI,hhI⟩,hx⟩ heh
  rw [Real.dist_eq] at H H'
  rw [D.frozenCellAdjoint_zero hT t htI x hx] at H'
  rw [← he]
  exact (abs_sub_le _ (pdot (t,x)) _).trans (by linarith)

end ClassicalPeriodicForwardData
end LSV
