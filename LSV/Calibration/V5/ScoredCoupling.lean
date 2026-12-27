/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Global
import LSV.Calibration.V5.ScoreSource
import LSV.Calibration.V5.Reduction

/-!
# Discharge of the scalar input with a bounded second price derivative

Only the one-dimensional scalar construction is used here. The factor
data and the correlation keep their original V5 hypotheses.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


/-- Embedding used for the scalar law API and the geometry of the cylinder. The auxiliary
factor is constant and does not enter the finite systems. -/
def Data.scalarModel (d : Data) : Interval.Model where
  T := d.T
  T_pos := d.T_pos
  I := d.I
  isOpen := d.isOpen
  interval := d.interval
  anchor := d.left
  anchor_mem := d.segment (left_mem_Icc.mpr d.lt.le)
  a := d.a
  b := fun _ => 0
  eta := fun _ => 1
  V := fun _ => 1
  rho := fun _ => 0
  ma := d.ma
  mb := measurable_const
  meta' := measurable_const
  mV := measurable_const
  mrho := measurable_const
  eta_pos := fun _ _ _ _ _ => one_pos
  V_pos := fun _ _ _ _ _ => one_pos
  normalized := ⟨1,one_pos,by simp⟩
  rhoStar := 0
  rho_lt := zero_lt_one
  correlation := by simp

def Target.scalarTarget (A : Target d) (J : SecondDerivative d) :
    Interval.Target d.scalarModel where
  amin := A.amin
  amax := A.amax
  K := J.K
  amin_pos := A.amin_pos
  bounds := A.bounds
  ax := J.ax
  axx := J.axx
  mx := J.mx
  mxx := J.mxx
  sections := by
    filter_upwards [J.sections,ae_restrict_mem measurableSet_Icc] with t hs ht
    refine ⟨?_,hs⟩
    have hl : LipschitzWith (Real.toNNReal A.K) (fun x => d.a (t,x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq,Real.dist_eq]
      exact (A.lip t ht x y).trans (mul_le_mul_of_nonneg_right
        (Real.le_coe_toNNReal _) (abs_nonneg _))
    exact hl.continuous


variable {μ : ProbabilityMeasure (ℝ × ℝ)}

theorem Target.scored_coupling (H : Target d) (J : SecondDerivative d)
    (B : Bounds P D) (hμ : P.Initial μ) :
    ∃ Z : Coupling d μ (PriceSpace d), PriceEquation d.a d.T Z.Q ∧
      Nonempty (ScoreData B Z.Q) ∧
      ∀ t ∈ Icc 0 d.T, Integrable Real.exp (Z.Q t : Measure ℝ) ∧
        (∫ x, Real.exp x ∂(Z.Q t : Measure ℝ)) = ∫ x, Real.exp x ∂(Z.Q 0 : Measure ℝ) := by
  let A := H.scalarTarget J
  have hi : Integrable Real.exp (μ.map Prod.fst : Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (integrable_map_measure continuous_exp.aestronglyMeasurable
      measurable_fst.aemeasurable).mpr hμ.2.1
  obtain ⟨W⟩ := A.realization μ hi
  let ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ) := W.ν
  have h₀ : scalarPathMarginal d.T d.T_pos.le ν 0 = μ.map Prod.fst := W.initial
  let X (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) := z (scalarTimeClamp d.T d.T_pos.le s)
  have hm (s : ℝ) : Measurable (X s) := ContinuousMap.measurable_eval _
  have hx : (ν : Measure _).map (X 0) = (μ : Measure (ℝ × ℝ)).fst := by
    change (scalarPathMarginal d.T d.T_pos.le ν 0 : Measure ℝ) = _
    rw [h₀,ProbabilityMeasure.toMeasure_map]
    rfl
  obtain ⟨nuPair,hnuPair,hfst,hmap⟩ := Interval.couple_initial μ (ν : Measure _) (X 0) (hm 0) hx
  let Z : Coupling d μ (PriceSpace d) := {
    ν := ⟨nuPair,hnuPair⟩
    w := fun p => (X 0 p.1,p.2)
    mw := ((hm 0).comp measurable_fst).prodMk measurable_snd
    joint := hmap
    X := fun s p => X s p.1
    Q := scalarPathMarginal d.T d.T_pos.le ν
    borel := by
      apply Continuous.measurable
      simp only [X]
      fun_prop
    continuous := fun p => p.1.continuous.comp (scalarTimeClamp d.T d.T_pos.le).continuous
    initial := ae_of_all _ fun _ => rfl
    price := by
      intro s
      change nuPair.map (X s ∘ Prod.fst) = (ν : Measure _).map (X s)
      rw [← Measure.map_map (hm s) measurable_fst,hfst] }

  have he : PriceEquation d.a d.T Z.Q := by
    obtain ⟨hc,_,_,_,_,_,_,hf⟩ := W.equation
    exact ⟨hc,hf⟩
  have hr : 1 < B.order := by linarith [B.order_gt]
  obtain ⟨C,hC,k⟩ := scalar_score_bands A hr.le
  have ht : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), t ∈ Ioc 0 d.T := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioc
  refine ⟨Z,he,score_data_of_bands B W.density he.1 W.density.score_measurable ?_ ?_ hC.le
    (k μ W),W.price⟩
  · filter_upwards [ht] with t h
    simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
    exact ⟨_,Filter.EventuallyEq.rfl,W.price_derivative h⟩
  obtain ⟨_,_,hh⟩ := A.scalar_scores hr
  exact ht.mono fun t h => (hh μ W t h).2.2.1

/-- Global solution of every finite moment system and a common estimate.
No lower quadratic bound, uniform correlation gap or family of envelope
rates is used. Here the scalar second derivative suffices for (26). -/
theorem finite_rank_global_smooth (H : Target d) (J : SecondDerivative d)
    (B : Bounds P D) (hμ : P.Initial μ) :
    ∃ (Z : Coupling d μ (PriceSpace d)) (Y : ScoreData B Z.Q) (L₀ : ℝ),
      PriceEquation d.a d.T Z.Q ∧ 0 < L₀ ∧
      ∀ L ≥ L₀, ∃ hL : (P.rate + 4*P.alpha)*d.T^2 ≤ L,
      ∀ (ι : Type) [Fintype ι] (φ : ι → smoothCompactTests) (ε : ℝ), 0 < ε →
        let A := finiteStage P φ L hL
        ∃ (K : A.Projection Z ε) (m : ℝ → ι → ℝ),
          Continuous m ∧ m 0 = A.initial μ ∧ K.Solves φ m d.T ∧
          ∀ t : Ioc (0:ℝ) d.T, let v := K.θ (t,m t)
          IntegrableOn (K.spent φ m) (Ioc 0 t.val) ∧
          L/2 * (A.atTime t).budget v (Z.Q t) P.U + ε/2 * ∑ i, (v i)^2 +
            (∫ s in Ioc 0 t.val, K.spent φ m s) ≤ Y.cap H L μ := by
  obtain ⟨Z,eq,⟨Y⟩,_⟩ := H.scored_coupling J B hμ
  obtain ⟨L,hL,h⟩ := finite_rank_global H B hμ Z eq Y
  exact ⟨Z,Y,L,eq,hL,h⟩

end
end LSV.Calibration.V5
