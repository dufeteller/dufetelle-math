import DufetelleMath.MathematicalFinance.TangentSobolevCurrents
import Foundations.Analysis.LpBoundedMultiplier
import Foundations.MeasureTheory.L2FibreIntegral
import Mathlib.Topology.ContinuousMap.Compact

/-! Supremum norm dependence of the unit-periodic tangent currents. -/

open MeasureTheory Set LSV LSV.CommonMarginal
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev State := PeriodicRectangleL2 1 1
private abbrev Sobolev := periodicSobolevH1 1 1
private abbrev Coefficients := Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ

private def valueCoordinate : Sobolev →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ State (State × State)).comp (periodicSobolevH1 1 1).subtypeL

private def priceGradientCoordinate : Sobolev →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ State State).comp
    ((ContinuousLinearMap.snd ℝ State (State × State)).comp (periodicSobolevH1 1 1).subtypeL)

private def factorGradientCoordinate : Sobolev →L[ℝ] State :=
  (ContinuousLinearMap.snd ℝ State State).comp
    ((ContinuousLinearMap.snd ℝ State (State × State)).comp (periodicSobolevH1 1 1).subtypeL)

local instance unitCellProbability : IsProbabilityMeasure (cellMeasure 1) := ⟨by simp [cellMeasure]⟩

private def averageFibre : State →L[ℝ] State := Analysis.l2FibreProjection

private def multiplyCoefficient (c : Coefficients) (i : Fin 9) : State →L[ℝ] State := Analysis.lpBoundedMultiplier (c i)

private def separatedCurrentKernel (c : Coefficients) (i j : Fin 9) : State →L[ℝ] State := (multiplyCoefficient c i).comp (averageFibre.comp (multiplyCoefficient c j))

private def priceCurrent (c : Coefficients) : Sobolev →L[ℝ] State :=
  (multiplyCoefficient c 0).comp priceGradientCoordinate + (multiplyCoefficient c 1).comp factorGradientCoordinate -
    (separatedCurrentKernel c 2 3).comp priceGradientCoordinate + (multiplyCoefficient c 5).comp valueCoordinate -
    (separatedCurrentKernel c 6 3).comp valueCoordinate - (separatedCurrentKernel c 2 4).comp valueCoordinate

private def factorCurrent (c : Coefficients) : Sobolev →L[ℝ] State :=
  (multiplyCoefficient c 7).comp factorGradientCoordinate + (multiplyCoefficient c 8).comp valueCoordinate

/-- The current with assigned bounded coefficient fields, assembled from
multiplications, fibre averaging and the two Sobolev gradient coordinates. -/
def tangentCurrentsFromCoefficients (c : Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    periodicSobolevH1 1 1 →L[ℝ] PeriodicRectangleL2 1 1 × PeriodicRectangleL2 1 1 :=
  (ContinuousLinearMap.inl ℝ State State).comp (priceCurrent c) +
    (ContinuousLinearMap.inr ℝ State State).comp (factorCurrent c)

/-- The assembled current is continuous in operator norm for uniform
convergence of the nine spatial coefficients. -/
theorem continuous_tangentCurrentsFromCoefficients : Continuous tangentCurrentsFromCoefficients := by
  have cM (i : Fin 9) : Continuous (fun c : Coefficients => multiplyCoefficient c i) :=
    (Analysis.lipschitz_lpBoundedMultiplier (p := 2) (μ := (cellMeasure 1).prod (cellMeasure 1))).continuous.comp
      (continuous_apply i)
  have cK (i j : Fin 9) : Continuous (fun c : Coefficients => separatedCurrentKernel c i j) :=
    (cM i).clm_comp (continuous_const.clm_comp (cM j))
  have cX : Continuous priceCurrent :=
    (((((cM 0).clm_comp continuous_const).add ((cM 1).clm_comp continuous_const)).sub
      ((cK 2 3).clm_comp continuous_const)).add ((cM 5).clm_comp continuous_const)).sub
      ((cK 6 3).clm_comp continuous_const) |>.sub ((cK 2 4).clm_comp continuous_const)
  have cY : Continuous factorCurrent :=
    ((cM 7).clm_comp continuous_const).add ((cM 8).clm_comp continuous_const)
  exact (continuous_const.clm_comp cX).add (continuous_const.clm_comp cY)

private abbrev unitRectangle := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
private abbrev unitMeasure := (cellMeasure 1).prod (cellMeasure 1)

private theorem ae_unitRectangle : ∀ᵐ z ∂unitMeasure, z ∈ unitRectangle := by
  have hy : ∀ᵐ y ∂cellMeasure 1, y ∈ Icc (0 : ℝ) 1 := by
    change ∀ᵐ y ∂(ENNReal.ofReal (1 : ℝ)⁻¹ • volume.restrict (Icc 0 1)), y ∈ Icc (0 : ℝ) 1
    simp only [inv_one, ENNReal.ofReal_one, one_smul]
    exact ae_restrict_mem measurableSet_Icc
  exact (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    (hy.mono (fun x hx => hy.mono (fun y hy' => ⟨hx,hy'⟩)))

private theorem m_eval (c : Coefficients) (d : TorusLSVData)
    (hc : ∀ i z, z ∈ unitRectangle → c i z = tangentCurrentCoefficientVector d z i)
    (i : Fin 9) (w : State) (f : ℝ × ℝ → ℝ) (hw : w =ᵐ[unitMeasure] f) :
    multiplyCoefficient c i w =ᵐ[unitMeasure] fun z => tangentCurrentCoefficientVector d z i * f z := by
  filter_upwards [Analysis.lpBoundedMultiplier_coe (c i) w, hw, ae_unitRectangle] with z h₁ h₂ hz
  change (Analysis.lpBoundedMultiplier (c i) w) z = _
  rw [h₁,h₂,hc i z hz]

private theorem avg_eval (w : State) (f : ℝ × ℝ → ℝ) (hw : w =ᵐ[unitMeasure] f) :
    averageFibre w =ᵐ[unitMeasure] fun z => marginal 1 f z.1 := by
  have h : (fun x => ∫ y, w (x,y) ∂cellMeasure 1) =ᵐ[cellMeasure 1] fun x => marginal 1 f x := by
    filter_upwards [Measure.ae_ae_of_ae_prod hw] with x hx
    rw [integral_congr_ae hx]
    simp [cellMeasure, marginal]
  have hh := (measurePreserving_fst (μ := cellMeasure 1) (ν := cellMeasure 1)).quasiMeasurePreserving.ae_eq_comp h
  exact (Analysis.l2FibreProjection_coe w).trans hh

private theorem k_eval (c : Coefficients) (d : TorusLSVData)
    (hc : ∀ i z, z ∈ unitRectangle → c i z = tangentCurrentCoefficientVector d z i)
    (i j : Fin 9) (w : State) (f : ℝ × ℝ → ℝ) (hw : w =ᵐ[unitMeasure] f) :
    separatedCurrentKernel c i j w =ᵐ[unitMeasure] fun z => tangentCurrentCoefficientVector d z i *
      marginal 1 (fun w => tangentCurrentCoefficientVector d w j * f w) z.1 :=
  m_eval c d hc i _ _ (avg_eval _ _ (m_eval c d hc j w f hw))

private theorem add_eval {u v : State} {f g : ℝ × ℝ → ℝ} (hu : u =ᵐ[unitMeasure] f) (hv : v =ᵐ[unitMeasure] g) :
    (u + v : State) =ᵐ[unitMeasure] fun z => f z + g z :=
  (Lp.coeFn_add u v).trans (hu.add hv)

private theorem sub_eval {u v : State} {f g : ℝ × ℝ → ℝ} (hu : u =ᵐ[unitMeasure] f) (hv : v =ᵐ[unitMeasure] g) :
    (u - v : State) =ᵐ[unitMeasure] fun z => f z - g z :=
  (Lp.coeFn_sub u v).trans (hu.sub hv)

set_option maxHeartbeats 1500000 in
/-- The assembled operator is exactly the physical pair of currents on the
smooth core when its nine coefficient fields agree on the unit rectangle. -/
theorem tangentCurrentsFromCoefficients_on_smooth
    (c : Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ) (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (hc : ∀ i z, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → c i z = tangentCurrentCoefficientVector d z i)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1) :
    let F := tangentCurrentsFromCoefficients c (smoothPeriodicSobolevTest u su pu)
    (F.1 : ℝ × ℝ → ℝ) =ᵐ[(cellMeasure 1).prod (cellMeasure 1)] tangentPriceCurrent d u ∧
      (F.2 : ℝ × ℝ → ℝ) =ᵐ[(cellMeasure 1).prod (cellMeasure 1)] tangentFactorCurrent d u := by
  let w := smoothPeriodicSobolevTest u su pu
  have v0 : valueCoordinate w =ᵐ[unitMeasure] u :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 su.continuous)
  have vx : priceGradientCoordinate w =ᵐ[unitMeasure] partialX u :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 (smooth_partialX u su).continuous)
  have vy : factorGradientCoordinate w =ᵐ[unitMeasure] partialY u :=
    MemLp.coeFn_toLp (continuous_memLp_periodicRectangle 1 1 (smooth_partialY u su).continuous)
  have x0 := m_eval c d hc 0 _ _ vx
  have x1 := m_eval c d hc 1 _ _ vy
  have x23 := k_eval c d hc 2 3 _ _ vx
  have x5 := m_eval c d hc 5 _ _ v0
  have x63 := k_eval c d hc 6 3 _ _ v0
  have x24 := k_eval c d hc 2 4 _ _ v0
  have xa := sub_eval (sub_eval (add_eval (sub_eval (add_eval x0 x1) x23) x5) x63) x24
  have ya := add_eval (m_eval c d hc 7 _ _ vy) (m_eval c d hc 8 _ _ v0)
  have ex : (tangentCurrentsFromCoefficients c w).1 = priceCurrent c w := by
    change priceCurrent c w + 0 = priceCurrent c w
    rw [add_zero]
  have ey : (tangentCurrentsFromCoefficients c w).2 = factorCurrent c w := by
    change 0 + factorCurrent c w = factorCurrent c w
    rw [zero_add]
  change ((tangentCurrentsFromCoefficients c w).1 : ℝ × ℝ → ℝ) =ᵐ[unitMeasure] tangentPriceCurrent d u ∧
    ((tangentCurrentsFromCoefficients c w).2 : ℝ × ℝ → ℝ) =ᵐ[unitMeasure] tangentFactorCurrent d u
  rw [ex,ey]
  constructor
  · refine xa.trans (ae_of_all _ fun z => ?_)
    let k := tangentMomentKernel d.Ly d.p d.V
    let cross := tangentMixedMultiplier d
    have sk : ContDiff ℝ ∞ k := (tangent_torus_current_regularity d u su (by rwa [hx,hy])).1.1
    have sc : ContDiff ℝ ∞ cross :=
      (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
    change d.aw z / 2 * partialX u z + cross z * partialY u z -
      d.P z / 2 * marginal 1 (fun s => k s * partialX u s) z.1 + tangentPriceRemainderMultiplier d z * u z -
      tangentPriceRemainderMeanMultiplier d z * marginal 1 (fun s => k s * u s) z.1 -
      d.P z / 2 * marginal 1 (fun s => partialX k s * u s) z.1 = tangentPriceCurrent d u z
    have he := tangent_horizontal_current_decomposition d.Ly d.aw cross d.p k u
      (d.smooth_aw.of_le (by simp)) (sc.of_le (by simp)) (d.sp.of_le (by simp))
      (sk.of_le (by simp)) (su.of_le (by simp)) z.1 z.2
    rw [← hy]
    change _ = (partialX (tangentDiagonalProfile d.Ly d.aw d.p k u) z + tangentDiagonalProfile d.Ly d.aw d.p k u z) / 2 +
      partialY (tangentCrossedProfile d.Ly cross d.p k u) z
    dsimp only at he
    rw [he]
    unfold tangentPriceRemainderMultiplier tangentPriceRemainderMeanMultiplier tangentMomentDirection TorusLSVData.P
    ring
  · refine ya.trans (ae_of_all _ fun z => ?_)
    exact (tangent_vertical_current_decomposition (fun z => d.eta z.2 ^ 2) (fun z => d.b z.2) u
      (((d.seta.comp contDiff_snd).pow 2).of_le (by simp)) (su.of_le (by simp)) z.1 z.2).symm

/-- The spatial form associated with the assembled tangent currents, with the
negative distributional divergence convention of the energy operator. -/
def tangentSpatialOperatorFromCoefficients
    (c : Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    periodicSobolevH1 1 1 →L[ℝ] periodicSobolevHminusOne 1 1 :=
  (periodicCurrentsNegativeDivergence 1 1).comp (tangentCurrentsFromCoefficients c)

local instance spatialFormNorm : NormedAddCommGroup
    (periodicSobolevH1 1 1 →L[ℝ] periodicSobolevHminusOne 1 1) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (periodicSobolevH1 1 1) (periodicSobolevH1 1 1 →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The spatial form is operator-norm continuous in the uniform norms of the
nine coefficient fields. -/
theorem continuous_tangentSpatialOperatorFromCoefficients :
    Continuous tangentSpatialOperatorFromCoefficients :=
  continuous_const.clm_comp continuous_tangentCurrentsFromCoefficients

/-- The continuous coefficient construction extends the exact physical
negative tangent generator from the smooth periodic core. -/
theorem tangentSpatialOperatorFromCoefficients_on_smooth
    (c : Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ) (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (hc : ∀ i z, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → c i z = tangentCurrentCoefficientVector d z i)
    (u v : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1) :
    tangentSpatialOperatorFromCoefficients c (smoothPeriodicSobolevTest u su pu)
      (smoothPeriodicSobolevTest v sv pv) =
      -(∫ z, v z * (partialX (tangentPriceCurrent d u) z + partialY (tangentFactorCurrent d u) z)
        ∂rectangleMeasure 1 1) :=
  tangent_spatial_operator_core d hx hy (tangentCurrentsFromCoefficients c)
    (tangentCurrentsFromCoefficients_on_smooth c d hx hy hc) u v su sv pu pv

local instance compactUnitRectangle : CompactSpace (↥unitRectangle) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

private def rectangleClamp : C(ℝ × ℝ, ↥unitRectangle) := by
  let clamp (x : ℝ) := max 0 (min x 1)
  have continuousClamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have inside (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  exact ⟨fun z => ⟨(clamp z.1,clamp z.2),inside z.1,inside z.2⟩,
    ((continuousClamp.comp continuous_fst).prodMk (continuousClamp.comp continuous_snd)).subtype_mk _⟩

private def extendCoefficient : C(↥unitRectangle, ℝ) →L[ℝ] BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  (BoundedContinuousFunction.compContinuousCLM ℝ ℝ rectangleClamp).comp
    (ContinuousMap.linearIsometryBoundedOfCompact (↥unitRectangle) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem rectangleClamp_val (z : ℝ × ℝ) (hz : z ∈ unitRectangle) :
    (rectangleClamp z).val = z := by
  change (max 0 (min z.1 1), max 0 (min z.2 1)) = z
  rw [min_eq_left hz.1.2, min_eq_left hz.2.2, max_eq_right hz.1.1, max_eq_right hz.2.1]

/-- Extend a continuous field on the closed unit rectangle by clamping
each coordinate. This gives a bounded continuous field on the plane. -/
def unitRectangleExtension : C(↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ℝ) →L[ℝ]
    BoundedContinuousFunction (ℝ × ℝ) ℝ := extendCoefficient

/-- The clamped extension equals the original field on the rectangle. -/
theorem unitRectangleExtension_apply (f : C(↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ℝ))
    (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    unitRectangleExtension f z = f ⟨z,hz⟩ := by
  change f (rectangleClamp z) = f ⟨z,hz⟩
  rw [show rectangleClamp z = ⟨z,hz⟩ from Subtype.ext (rectangleClamp_val z hz)]

/-- Clamping preserves the supremum norm of the coefficient on the cell. -/
theorem norm_unitRectangleExtension (f : C(↥unitRectangle, ℝ)) :
    ‖unitRectangleExtension f‖ = ‖f‖ := by
  let B := ContinuousMap.linearIsometryBoundedOfCompact (↥unitRectangle) ℝ ℝ
  have he : unitRectangleExtension f = (B f).compContinuous rectangleClamp := rfl
  refine le_antisymm ?_ ((ContinuousMap.norm_le f (norm_nonneg _)).mpr fun z => ?_)
  · rw [he]
    exact (BoundedContinuousFunction.norm_compContinuous_le (B f) rectangleClamp).trans_eq (B.norm_map f)
  · have h := (unitRectangleExtension f).norm_coe_le_norm z.val
    rwa [unitRectangleExtension_apply f z.val z.prop] at h

/-- Jointly continuous real fields on the unit rectangle extend by
clamping to a family of bounded continuous coefficients. The family is
continuous in the supremum norm. -/
theorem exists_continuous_unitRectangleExtension {P : Type*} [TopologicalSpace P]
    (f : C(P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ℝ)) :
    ∃ a : P → BoundedContinuousFunction (ℝ × ℝ) ℝ, Continuous a ∧
      ∀ p z (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), a p z = f (p, ⟨z, hz⟩) := by
  refine ⟨fun p => extendCoefficient (f.curry p), extendCoefficient.continuous.comp f.curry.continuous, ?_⟩
  intro p z hz
  change f (p, rectangleClamp z) = f (p, ⟨z, hz⟩)
  rw [show rectangleClamp z = ⟨z, hz⟩ from Subtype.ext (rectangleClamp_val z hz)]

private def coefficientOnUnitRectangle {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥unitRectangle => tangentCurrentCoefficientVector (d w.1) w.2.val)) (i : Fin 9) :
    C(P × ↥unitRectangle, ℝ) :=
  ⟨fun w => tangentCurrentCoefficientVector (d w.1) w.2.val i, (continuous_apply i).comp hc⟩

/-- Extend the nine physical coefficient paths from the compact rectangle
by clamping. The paths retain their original values on the rectangle. -/
def tangentCoefficientPath {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val)) :
    P → Fin 9 → BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  fun p i => extendCoefficient ((coefficientOnUnitRectangle d hc i).curry p)

/-- Joint continuity on the compact spatial rectangle gives continuity of
the extended paths in the supremum norms of their coefficients. -/
theorem continuous_tangentCoefficientPath {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val)) : Continuous (tangentCoefficientPath d hc) :=
  continuous_pi fun i => extendCoefficient.continuous.comp (coefficientOnUnitRectangle d hc i).curry.continuous

/-- Clamping is the identity on the spatial rectangle used by the generator. -/
theorem tangentCoefficientPath_eq_on_rectangle {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val))
    (p : P) (i : Fin 9) (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    tangentCoefficientPath d hc p i z = tangentCurrentCoefficientVector (d p) z i := by
  change tangentCurrentCoefficientVector (d p) (rectangleClamp z).val i = _
  rw [rectangleClamp_val z hz]

/-- The bounded spatial generators vary continuously in operator norm for
jointly continuous families of the nine physical coefficient fields. -/
theorem continuous_tangentSpatialOperatorPath {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val)) :
    Continuous (fun p => tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc p)) :=
  continuous_tangentSpatialOperatorFromCoefficients.comp (continuous_tangentCoefficientPath d hc)

/-- On the unit torus there is a continuous family of bounded negative
spatial generators with the exact physical action on smooth tests. -/
theorem exists_continuous_tangentSpatialOperator {P : Type*} [TopologicalSpace P]
    (d : P → TorusLSVData) (hx : ∀ p, (d p).Lx = 1) (hy : ∀ p, (d p).Ly = 1)
    (hc : Continuous (fun w : P × ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
      tangentCurrentCoefficientVector (d w.1) w.2.val)) :
    ∃ B : P → periodicSobolevH1 1 1 →L[ℝ] periodicSobolevHminusOne 1 1, Continuous B ∧
      ∀ p (u v : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
        (pu : PeriodicXY u 1 1) (pv : PeriodicXY v 1 1),
        B p (smoothPeriodicSobolevTest u su pu) (smoothPeriodicSobolevTest v sv pv) =
          -(∫ z, v z * (partialX (tangentPriceCurrent (d p) u) z + partialY (tangentFactorCurrent (d p) u) z)
            ∂rectangleMeasure 1 1) := by
  refine ⟨fun p => tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc p),
    continuous_tangentSpatialOperatorPath d hc, ?_⟩
  intro p
  exact tangentSpatialOperatorFromCoefficients_on_smooth _ (d p) (hx p) (hy p)
    (tangentCoefficientPath_eq_on_rectangle d hc p)

end
end DufetelleMath.MathematicalFinance
