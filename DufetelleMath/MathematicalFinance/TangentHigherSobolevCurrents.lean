/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicHigherSobolevWeight
import DufetelleMath.MathematicalFinance.PeriodicHigherFibreProjection
import DufetelleMath.MathematicalFinance.TangentCoefficientOperators
import Foundations.Analysis.TimeEnergyOperator

/-! The two physical tangent currents on the higher Sobolev graphs. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

local notation "H" => periodicSobolevHn 1 1
private abbrev Smooth := smoothPeriodicFunctions 1 1
private abbrev HigherForm (s : ℕ) := H (s + 2) →L[ℝ] H s

local instance higherFormNorm (s : ℕ) : NormedAddCommGroup (HigherForm s) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H (s + 2)) (H s)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

/-- Assemble the tangent currents using multiplication by the six fields
`aw`, `p`, the moment kernel, the mixed multiplier, `η²` and `b`, respectively.
The multipliers act before differentiation on the full input order `s+2`. -/
def tangentHigherCurrentsFromMultipliers (s : ℕ) (M : Fin 6 → H (s + 2) →L[ℝ] H (s + 2)) :
    H (s + 2) →L[ℝ] H (s + 1) × H (s + 1) :=
  let I := ContinuousLinearMap.id ℝ (H (s + 2))
  let K := (M 1).comp ((periodicHigherFibreProjection (s + 2)).comp (M 2))
  let T := (M 0).comp (I - K)
  let S := (M 3).comp (I - (1 / 2 : ℝ) • K)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))
  let Dx := periodicSobolevHnDx 1 1 (s + 1)
  let Dy := periodicSobolevHnDy 1 1 (s + 1)
  ((1 / 2 : ℝ) • (Dx.comp T + R.comp T) + Dy.comp S).prod
    ((1 / 2 : ℝ) • Dy.comp (M 4) - R.comp (M 5))

/-- The higher negative generator is the negative divergence of the two
bounded currents, from `H^(s+2)` to `H^s`. -/
def tangentHigherSpatialOperatorFromMultipliers (s : ℕ)
    (M : Fin 6 → H (s + 2) →L[ℝ] H (s + 2)) : H (s + 2) →L[ℝ] H s :=
  let Dx := periodicSobolevHnDx 1 1 s
  let Dy := periodicSobolevHnDy 1 1 s
  let F := ContinuousLinearMap.fst ℝ (H (s + 1)) (H (s + 1))
  let G := ContinuousLinearMap.snd ℝ (H (s + 1)) (H (s + 1))
  (-(Dx.comp F + Dy.comp G)).comp (tangentHigherCurrentsFromMultipliers s M)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3600000 in
/-- Continuous families of multipliers give continuous strong spatial
operators in the corresponding operator norm. -/
theorem continuous_tangentHigherSpatialOperatorFromMultipliers {P : Type*} [TopologicalSpace P]
    (s : ℕ) (M : P → Fin 6 → H (s + 2) →L[ℝ] H (s + 2)) (hM : Continuous M) :
    Continuous (fun p => tangentHigherSpatialOperatorFromMultipliers s (M p)) := by
  let E := H (s + 2)
  let F := H (s + 1)
  let _ : NormedAddCommGroup (E →L[ℝ] E) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E E
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] F) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E F
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let I := ContinuousLinearMap.id ℝ (H (s + 2))
  let A := periodicHigherFibreProjection (s + 2)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))
  let Dx := periodicSobolevHnDx 1 1 (s + 1)
  let Dy := periodicSobolevHnDy 1 1 (s + 1)
  have cm (i : Fin 6) : Continuous (fun p => M p i) := (continuous_apply i).comp hM
  let K p := (M p 1).comp (A.comp (M p 2))
  let T p := (M p 0).comp (I - K p)
  let S p := (M p 3).comp (I - (1 / 2 : ℝ) • K p)
  have cK : Continuous K := (cm 1).clm_comp (continuous_const.clm_comp (cm 2))
  have cT : Continuous T := (cm 0).clm_comp (continuous_const.sub cK)
  have cHalfK : Continuous (fun p => (1 / 2 : ℝ) • K p) := cK.const_smul (1 / 2 : ℝ)
  have cS : Continuous S := (cm 3).clm_comp (continuous_const.sub cHalfK)
  let X p := (1 / 2 : ℝ) • (Dx.comp (T p) + R.comp (T p)) + Dy.comp (S p)
  let Y p := (1 / 2 : ℝ) • Dy.comp (M p 4) - R.comp (M p 5)
  have cDxT : Continuous (fun p => Dx.comp (T p)) := continuous_const.clm_comp cT
  have cRT : Continuous (fun p => R.comp (T p)) := continuous_const.clm_comp cT
  have cDyS : Continuous (fun p => Dy.comp (S p)) := continuous_const.clm_comp cS
  have cx : Continuous X := ((cDxT.add cRT).const_smul (1 / 2 : ℝ)).add cDyS
  have cDyM : Continuous (fun p => Dy.comp (M p 4)) := continuous_const.clm_comp (cm 4)
  have cRM : Continuous (fun p => R.comp (M p 5)) := continuous_const.clm_comp (cm 5)
  have cy : Continuous Y := (cDyM.const_smul (1 / 2 : ℝ)).sub cRM
  let prod := ContinuousLinearMap.prodL (𝕜 := ℝ) (E := H (s + 2)) (F := H (s + 1)) (G := H (s + 1)) ℝ
  exact continuous_const.clm_comp (prod.continuous.comp (cx.prodMk cy))

private def smulField (g u : Smooth) : Smooth :=
  ⟨fun z => g.val z * u.val z, g.prop.1.mul u.prop.1, g.prop.2.mul u.prop.2⟩

private def dxField (u : Smooth) : Smooth :=
  ⟨partialX u.val, smooth_partialX _ u.prop.1, periodicXY_partialX _ _ _ u.prop.1 u.prop.2⟩

private def dyField (u : Smooth) : Smooth :=
  ⟨partialY u.val, smooth_partialY _ u.prop.1, periodicXY_partialY _ _ _ u.prop.1 u.prop.2⟩

private def momentField (g : Fin 6 → Smooth) (u : Smooth) : Smooth :=
  smulField (g 1) (periodicSmoothFibreAverage (smulField (g 2) u))

private def priceField (g : Fin 6 → Smooth) (u : Smooth) : Smooth :=
  let T := smulField (g 0) (u - momentField g u)
  let S := smulField (g 3) (u - (1 / 2 : ℝ) • momentField g u)
  (1 / 2 : ℝ) • (dxField T + T) + dyField S

private def factorField (g : Fin 6 → Smooth) (u : Smooth) : Smooth :=
  (1 / 2 : ℝ) • dyField (smulField (g 4) u) - smulField (g 5) u

private theorem tangentHigherCurrentsFromMultipliers_on_smooth (s : ℕ)
    (M : Fin 6 → H (s + 2) →L[ℝ] H (s + 2)) (g : Fin 6 → Smooth)
    (hM : ∀ i u, M i (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
      smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) (smulField (g i) u))
    (u : Smooth) :
    tangentHigherCurrentsFromMultipliers s M (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
      (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) (priceField g u),
        smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) (factorField g u)) := by
  let q := smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2)
  let j := smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s + 1))
  let Dx := periodicSobolevHnDx 1 1 (s + 1)
  let Dy := periodicSobolevHnDy 1 1 (s + 1)
  let K := (M 1).comp ((periodicHigherFibreProjection (s + 2)).comp (M 2))
  let I := ContinuousLinearMap.id ℝ (H (s + 2))
  let T := (M 0).comp (I - K)
  let S := (M 3).comp (I - (1 / 2 : ℝ) • K)
  have hK : K (q u) = q (momentField g u) := by
    change M 1 (periodicHigherFibreProjection (s + 2) (M 2 (q u))) = _
    rw [hM 2, periodicHigherFibreProjection_on_smooth, hM 1]
    rfl
  have hT : T (q u) = q (smulField (g 0) (u - momentField g u)) := by
    change M 0 (q u - K (q u)) = _
    rw [hK, ← map_sub, hM 0]
  have hS : S (q u) = q (smulField (g 3) (u - (1 / 2 : ℝ) • momentField g u)) := by
    change M 3 (q u - (1 / 2 : ℝ) • K (q u)) = _
    rw [hK, ← map_smul, ← map_sub, hM 3]
  change ((1 / 2 : ℝ) • (Dx (T (q u)) + R (T (q u))) + Dy (S (q u)),
    (1 / 2 : ℝ) • Dy (M 4 (q u)) - R (M 5 (q u))) = _
  rw [hT, hS, hM 4, hM 5]
  simp only [q, periodicSobolevHnDx_on_smooth, periodicSobolevHnDy_on_smooth,
    periodicSobolevHnRestrict_on_smooth, Dx, Dy, R, priceField, factorField, map_add, map_sub, map_smul, dxField, dyField]

/-- The six smooth fields used by the strong tangent operator on the unit torus. -/
def tangentHigherSmoothCoefficients (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) : Fin 6 → Smooth := by
  let k := tangentMomentKernel d.Ly d.p d.V
  let C := tangentMixedMultiplier d
  have sk : ContDiff ℝ ∞ k := (d.smooth_w.sub contDiff_const).div
    (d.smooth_q.comp contDiff_fst) fun z => (d.q_pos z.1).ne'
  have pk : PeriodicXY k d.Lx d.Ly :=
    (d.per_w.map (· - 1)).div (periodic_liftX _ _ _ d.per_q)
  have sC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have pC : PeriodicXY C d.Lx d.Ly :=
    (d.per_rho.mul (d.per_aw.map Real.sqrt)).mul (periodic_liftY _ _ _ d.per_eta)
  exact ![⟨d.aw, d.smooth_aw, by simpa only [hx,hy] using d.per_aw⟩,
    ⟨d.p, d.sp, by simpa only [hx,hy] using d.per_p⟩,
    ⟨k, sk, by rwa [hx,hy] at pk⟩,
    ⟨C, sC, by rwa [hx,hy] at pC⟩,
    ⟨fun z => d.eta z.2 ^ 2, (d.seta.comp contDiff_snd).pow 2,
      by simpa only [hx,hy,liftY] using (periodic_liftY d.eta d.Lx d.Ly d.per_eta).map (· ^ 2)⟩,
    ⟨liftY d.b, d.sb.comp contDiff_snd, by simpa only [hx,hy] using periodic_liftY d.b d.Lx d.Ly d.per_b⟩]

private theorem priceField_physical (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) (u : Smooth) :
    (priceField (tangentHigherSmoothCoefficients d hx hy) u).val = tangentPriceCurrent d u.val := by
  let g := tangentHigherSmoothCoefficients d hx hy
  let k := tangentMomentKernel d.Ly d.p d.V
  let T := smulField (g 0) (u - momentField g u)
  let S := smulField (g 3) (u - (1 / 2 : ℝ) • momentField g u)
  have t : T.val = tangentDiagonalProfile d.Ly d.aw d.p k u.val := by
    funext z
    change d.aw z * (u.val z - d.p z * marginal 1 (fun w => k w * u.val w) z.1) = _
    simp only [tangentDiagonalProfile, tangentMomentDirection, hy]
    ring
  have c : S.val = tangentCrossedProfile d.Ly (tangentMixedMultiplier d) d.p k u.val := by
    funext z
    change tangentMixedMultiplier d z * (u.val z - (1 / 2 : ℝ) *
      (d.p z * marginal 1 (fun w => k w * u.val w) z.1)) = _
    simp only [tangentCrossedProfile, tangentMomentDirection, hy]
    ring
  funext z
  change (1 / 2 : ℝ) * (partialX T.val z + T.val z) + partialY S.val z = _
  rw [t,c]
  simp only [tangentPriceCurrent, k]
  ring

private theorem factorField_physical (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1) (u : Smooth) :
    (factorField (tangentHigherSmoothCoefficients d hx hy) u).val = tangentFactorCurrent d u.val := by
  funext z
  change (1 / 2 : ℝ) * partialY (fun w => d.eta w.2 ^ 2 * u.val w) z - d.b z.2 * u.val z = _
  unfold tangentFactorCurrent
  ring

/-- Bounded higher spatial operators for reference families whose
coefficient jets are jointly continuous on the compact cell. On the smooth
core the output is the jet of the negative divergence of the two physical
currents. -/
theorem exists_continuous_tangentHigherSpatialOperator {P : Type*} [TopologicalSpace P]
    (s : ℕ) (d : P → TorusLSVData) (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hc : ∀ (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2)),
      Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
        mixedPartial (α.val.1.val,α.val.2.val)
          (tangentHigherSmoothCoefficients (d w.1) (hx w.1) (hy w.1) i).val w.2.val)) :
    ∃ B : P → H (s + 2) →L[ℝ] H s, Continuous B ∧
      ∀ p (u : Smooth), ∃ v : Smooth,
        v.val = (fun z => -(partialX (tangentPriceCurrent (d p) u.val) z +
          partialY (tangentFactorCurrent (d p) u.val) z)) ∧
        B p (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
          smoothPeriodicHigherSobolevLinearMap 1 1 s v := by
  classical
  let c (p : P) := tangentHigherSmoothCoefficients (d p) (hx p) (hy p)
  let ν := (cellMeasure 1).prod (cellMeasure 1)
  have rect : ∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    have hh : ∀ᵐ y ∂cellMeasure 1, y ∈ Icc (0 : ℝ) 1 := by
      simpa only [cellMeasure, inv_one, ENNReal.ofReal_one, one_smul] using
        (ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc)
    exact (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
      (hh.mono fun x hx => hh.mono fun y hy => ⟨hx,hy⟩)
  have ext (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2)) :=
    exists_continuous_unitRectangleExtension
      ⟨fun w => mixedPartial (α.val.1.val,α.val.2.val) (c w.1 i).val w.2.val, hc i α⟩
  choose a ca ea using ext
  have ha (p : P) (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2)) :
      (a i α p : ℝ × ℝ → ℝ) =ᵐ[ν] mixedPartial (α.val.1.val,α.val.2.val) (c p i).val :=
    rect.mono fun z hz => ea i α p z hz
  let M p i := periodicHigherSobolevWeight (fun α => a i α p) (c p i) (ha p i)
  have contM : Continuous M := continuous_pi fun i =>
    continuous_periodicHigherSobolevWeight (fun p α => a i α p) (continuous_pi (ca i))
      (fun p => c p i) (fun p => ha p i)
  refine ⟨fun p => tangentHigherSpatialOperatorFromMultipliers s (M p),
    continuous_tangentHigherSpatialOperatorFromMultipliers s M contM, ?_⟩
  intro p u
  let X := priceField (c p) u
  let Y := factorField (c p) u
  let v := -(dxField X + dyField Y)
  have eq := tangentHigherCurrentsFromMultipliers_on_smooth s (M p) (c p)
    (fun i f => periodicHigherSobolevWeight_on_smooth _ _ f (ha p i)) u
  refine ⟨v, ?_, ?_⟩
  · change (fun z => -(partialX X.val z + partialY Y.val z)) = _
    rw [show X.val = _ from priceField_physical (d p) (hx p) (hy p) u,
      show Y.val = _ from factorField_physical (d p) (hx p) (hy p) u]
  · let j := smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1)
    let j₀ := smoothPeriodicHigherSobolevLinearMap 1 1 s
    let F := tangentHigherCurrentsFromMultipliers s (M p) (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u)
    change - (periodicSobolevHnDx 1 1 s F.1 + periodicSobolevHnDy 1 1 s F.2) = j₀ v
    rw [show F = (j X,j Y) from eq, periodicSobolevHnDx_on_smooth, periodicSobolevHnDy_on_smooth]
    rw [map_neg, map_add]
    rfl

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The higher parabolic operators vary continuously in operator norm for
jointly continuous jets of the physical coefficients. The time dependence
acts by pointwise evaluation of the strong spatial operator, adding the
weak time derivative of the same zero-trace graph. -/
theorem exists_continuous_tangentHigherParabolicFamily {P : Type*} [TopologicalSpace P]
    {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hc : ∀ (i : Fin 6) (α : PeriodicDerivativeIndex (s + 2)),
      Continuous (fun w : (P × ↥(Icc 0 T)) × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
        mixedPartial (α.val.1.val,α.val.2.val)
          (tangentHigherSmoothCoefficients (d w.1) (hx w.1) (hy w.1) i).val w.2.val)) :
    ∃ B : P → BoundedContinuousFunction ℝ (HigherForm s), Continuous B ∧
      (∀ p t (ht : t ∈ Icc 0 T) (u : Smooth), ∃ v : Smooth,
        v.val = (fun z => -(partialX (tangentPriceCurrent (d (p,⟨t,ht⟩)) u.val) z +
          partialY (tangentFactorCurrent (d (p,⟨t,ht⟩)) u.val) z)) ∧
        B p t (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
          smoothPeriodicHigherSobolevLinearMap 1 1 s v) ∧
      Continuous (fun p => Analysis.timeEnergyOperatorPath (μ := volume.restrict (Ioc 0 T))
        (periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)) 0 (B p)) := by
  obtain ⟨F, cF, hF⟩ := exists_continuous_tangentHigherSpatialOperator s d hx hy hc
  let path : P → BoundedContinuousFunction ℝ (HigherForm s) := Analysis.compactTimeOperatorPath hT ⟨F, cF⟩
  have cpath : Continuous path := Analysis.continuous_compactTimeOperatorPath hT ⟨F, cF⟩
  let J := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have cA : Continuous (fun p => Analysis.timeEnergyOperatorPath (μ := μ) J 0 (path p)) :=
    (Analysis.continuous_timeEnergyOperatorPath (μ := μ) J 0).comp cpath
  refine ⟨path, cpath, ?_, cA⟩
  intro p t ht u
  change ∃ v : Smooth, _ ∧ Analysis.compactTimeOperatorPath hT ⟨F, cF⟩ p t _ = _
  rw [Analysis.compactTimeOperatorPath_apply, Analysis.clampTimeInterval_apply_of_mem hT ht]
  exact hF (p, ⟨t,ht⟩) u

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
/-- Multipliers identifying the six smooth coefficients give the
physical negative divergence on the entire smooth spatial core. -/
theorem tangentHigherSpatialOperatorFromMultipliers_physical_on_smooth (s : ℕ)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (M : Fin 6 → H (s + 2) →L[ℝ] H (s + 2))
    (hM : ∀ i u, M i (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
      let g := tangentHigherSmoothCoefficients d hx hy i
      smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2)
        ⟨fun z => g.val z * u.val z, g.prop.1.mul u.prop.1, g.prop.2.mul u.prop.2⟩)
    (u : Smooth) :
    ∃ v : Smooth,
      v.val = (fun z => -(partialX (tangentPriceCurrent d u.val) z +
        partialY (tangentFactorCurrent d u.val) z)) ∧
      tangentHigherSpatialOperatorFromMultipliers s M (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
        smoothPeriodicHigherSobolevLinearMap 1 1 s v := by
  let c := tangentHigherSmoothCoefficients d hx hy
  let X := priceField c u
  let Y := factorField c u
  let v := -(dxField X + dyField Y)
  have eq := tangentHigherCurrentsFromMultipliers_on_smooth s M c hM u
  refine ⟨v, ?_, ?_⟩
  · change (fun z => -(partialX X.val z + partialY Y.val z)) = _
    rw [show X.val = _ from priceField_physical d hx hy u,
      show Y.val = _ from factorField_physical d hx hy u]
  · let j := smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1)
    let j₀ := smoothPeriodicHigherSobolevLinearMap 1 1 s
    let F := tangentHigherCurrentsFromMultipliers s M (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u)
    change -(periodicSobolevHnDx 1 1 s F.1 + periodicSobolevHnDy 1 1 s F.2) = j₀ v
    rw [show F = (j X,j Y) from eq, periodicSobolevHnDx_on_smooth, periodicSobolevHnDy_on_smooth]
    rw [map_neg, map_add]
    rfl



/-- The higher current pair agrees componentwise with the physical currents
on the smooth core. This exposes their jets before taking divergence. -/
theorem tangentHigherCurrentsFromMultipliers_physical_on_smooth (s : ℕ)
    (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (M : Fin 6 → H (s + 2) →L[ℝ] H (s + 2))
    (hM : ∀ i u, M i (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
      let g := tangentHigherSmoothCoefficients d hx hy i
      smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2)
        ⟨fun z => g.val z * u.val z, g.prop.1.mul u.prop.1, g.prop.2.mul u.prop.2⟩)
    (u : Smooth) :
    ∃ x y : Smooth, x.val = tangentPriceCurrent d u.val ∧ y.val = tangentFactorCurrent d u.val ∧
      tangentHigherCurrentsFromMultipliers s M (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 2) u) =
        (smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) x, smoothPeriodicHigherSobolevLinearMap 1 1 (s + 1) y) := by
  let c := tangentHigherSmoothCoefficients d hx hy
  exact ⟨priceField c u, factorField c u, priceField_physical d hx hy u, factorField_physical d hx hy u,
    tangentHigherCurrentsFromMultipliers_on_smooth s M c hM u⟩

end
end DufetelleMath.MathematicalFinance
