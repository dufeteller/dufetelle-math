/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentReferenceInterpolation

/-! Joint spatial coefficient regularity along the periodic tangent interpolation. -/

open LSV Set MeasureTheory
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

private abbrev Plane := ℝ × ℝ

/-- A smooth spatial family with jointly continuous values and first spatial derivatives. -/
structure TangentSpatialJetContinuity {P : Type*} [TopologicalSpace P] (F : P → Plane → ℝ) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (F p)
  value : Continuous (Function.uncurry F)
  dx : Continuous (fun w : P × Plane => partialX (F w.1) w.2)
  dy : Continuous (fun w : P × Plane => partialY (F w.1) w.2)

namespace TangentSpatialJetContinuity

variable {P : Type*} [TopologicalSpace P] {F G : P → Plane → ℝ}

private theorem const (c : P → ℝ) (hc : Continuous c) : TangentSpatialJetContinuity (fun p _ => c p) := by
  refine ⟨fun _ => contDiff_const, hc.comp continuous_fst, ?_, ?_⟩ <;>
    simpa [partialX, partialY] using (continuous_const : Continuous (fun _ : P × Plane => (0 : ℝ)))

private theorem mul (hF : TangentSpatialJetContinuity F) (hG : TangentSpatialJetContinuity G) : TangentSpatialJetContinuity (fun p z => F p z * G p z) := by
  refine ⟨fun p => (hF.smooth p).mul (hG.smooth p), hF.value.mul hG.value, ?_, ?_⟩
  · convert (hF.dx.mul hG.value).add (hF.value.mul hG.dx) using 1
    funext w
    exact (smooth_slice_derivative_x _ ((hF.smooth _).mul (hG.smooth _)) w.2.1 w.2.2).unique
      ((smooth_slice_derivative_x _ (hF.smooth _) w.2.1 w.2.2).mul
        (smooth_slice_derivative_x _ (hG.smooth _) w.2.1 w.2.2))
  · convert (hF.dy.mul hG.value).add (hF.value.mul hG.dy) using 1
    funext w
    exact (smooth_slice_derivative_y _ ((hF.smooth _).mul (hG.smooth _)) w.2.1 w.2.2).unique
      ((smooth_slice_derivative_y _ (hF.smooth _) w.2.1 w.2.2).mul
        (smooth_slice_derivative_y _ (hG.smooth _) w.2.1 w.2.2))

private theorem add (hF : TangentSpatialJetContinuity F) (hG : TangentSpatialJetContinuity G) : TangentSpatialJetContinuity (fun p z => F p z + G p z) := by
  refine ⟨fun p => (hF.smooth p).add (hG.smooth p), hF.value.add hG.value, ?_, ?_⟩
  · convert hF.dx.add hG.dx using 1
    funext w
    exact (smooth_slice_derivative_x _ ((hF.smooth _).add (hG.smooth _)) w.2.1 w.2.2).unique
      ((smooth_slice_derivative_x _ (hF.smooth _) w.2.1 w.2.2).add
        (smooth_slice_derivative_x _ (hG.smooth _) w.2.1 w.2.2))
  · convert hF.dy.add hG.dy using 1
    funext w
    exact (smooth_slice_derivative_y _ ((hF.smooth _).add (hG.smooth _)) w.2.1 w.2.2).unique
      ((smooth_slice_derivative_y _ (hF.smooth _) w.2.1 w.2.2).add
        (smooth_slice_derivative_y _ (hG.smooth _) w.2.1 w.2.2))

private theorem div (hF : TangentSpatialJetContinuity F) (hG : TangentSpatialJetContinuity G) (hg : ∀ p z, G p z ≠ 0) :
    TangentSpatialJetContinuity (fun p z => F p z / G p z) := by
  have hs p := (hF.smooth p).div (hG.smooth p) (hg p)
  refine ⟨hs, hF.value.div hG.value (fun w => hg w.1 w.2), ?_, ?_⟩
  · convert ((hF.dx.mul hG.value).sub (hF.value.mul hG.dx)).div (hG.value.pow 2)
      (fun w => pow_ne_zero 2 (hg w.1 w.2)) using 1
    funext w
    exact (smooth_slice_derivative_x _ (hs _) w.2.1 w.2.2).unique
      ((smooth_slice_derivative_x _ (hF.smooth _) w.2.1 w.2.2).div
        (smooth_slice_derivative_x _ (hG.smooth _) w.2.1 w.2.2) (hg w.1 w.2))
  · convert ((hF.dy.mul hG.value).sub (hF.value.mul hG.dy)).div (hG.value.pow 2)
      (fun w => pow_ne_zero 2 (hg w.1 w.2)) using 1
    funext w
    exact (smooth_slice_derivative_y _ (hs _) w.2.1 w.2.2).unique
      ((smooth_slice_derivative_y _ (hF.smooth _) w.2.1 w.2.2).div
        (smooth_slice_derivative_y _ (hG.smooth _) w.2.1 w.2.2) (hg w.1 w.2))

private theorem sqrt (hF : TangentSpatialJetContinuity F) (hf : ∀ p z, 0 < F p z) :
    TangentSpatialJetContinuity (fun p z => Real.sqrt (F p z)) := by
  have hs p := (hF.smooth p).sqrt (fun z => (hf p z).ne')
  have hv : Continuous (fun w : P × Plane => 2 * Real.sqrt (F w.1 w.2)) :=
    continuous_const.mul (Real.continuous_sqrt.comp hF.value)
  have hn (w : P × Plane) : 2 * Real.sqrt (F w.1 w.2) ≠ 0 :=
    (mul_pos (by norm_num) (Real.sqrt_pos_of_pos (hf w.1 w.2))).ne'
  refine ⟨hs, Real.continuous_sqrt.comp hF.value, ?_, ?_⟩
  · convert hF.dx.div hv hn using 1
    funext w
    exact (smooth_slice_derivative_x _ (hs _) w.2.1 w.2.2).unique
      ((smooth_slice_derivative_x _ (hF.smooth _) w.2.1 w.2.2).sqrt (hf w.1 w.2).ne')
  · convert hF.dy.div hv hn using 1
    funext w
    exact (smooth_slice_derivative_y _ (hs _) w.2.1 w.2.2).unique
      ((smooth_slice_derivative_y _ (hF.smooth _) w.2.1 w.2.2).sqrt (hf w.1 w.2).ne')

private theorem marginal_value [FirstCountableTopology P] [LocallyCompactSpace P]
    (L : ℝ) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun w : P × Plane => marginal L (F w.1) w.2.1) := by
  apply continuous_parametric_integral_of_continuous (μ := volume) (s := Icc 0 L) _ isCompact_Icc
  exact hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd))

private theorem marginal [FirstCountableTopology P] [LocallyCompactSpace P]
    (L : ℝ) (hF : TangentSpatialJetContinuity F) : TangentSpatialJetContinuity (fun p z => LSV.marginal L (F p) z.1) := by
  have hs (p : P) : ContDiff ℝ ∞ (fun z : Plane => LSV.marginal L (F p) z.1) :=
    (smooth_marginal L (F p) (hF.smooth p)).comp contDiff_fst
  refine ⟨hs, marginal_value L hF.value, ?_, ?_⟩
  · convert marginal_value (F := fun p => partialX (F p)) L hF.dx using 1
    funext w
    exact (smooth_slice_derivative_x _ (hs _) w.2.1 w.2.2).unique
      (marginal_derivative L (F w.1) (hF.smooth _) w.2.1)
  · convert (continuous_const : Continuous (fun _ : P × Plane => (0 : ℝ))) using 1
    funext w
    exact (smooth_slice_derivative_y _ (hs _) w.2.1 w.2.2).unique (hasDerivAt_const w.2.2 (LSV.marginal L (F w.1) w.2.1))

private theorem pullback {Q : Type*} [TopologicalSpace Q] (hF : TangentSpatialJetContinuity F) (f : Q → P)
    (hf : Continuous f) : TangentSpatialJetContinuity (fun q => F (f q)) :=
  ⟨fun q => hF.smooth (f q), hF.value.comp ((hf.comp continuous_fst).prodMk continuous_snd),
    hF.dx.comp ((hf.comp continuous_fst).prodMk continuous_snd),
    hF.dy.comp ((hf.comp continuous_fst).prodMk continuous_snd)⟩

end TangentSpatialJetContinuity

/-- The spatial first derivatives and values of the six primitive fields
vary jointly continuously with the parameter. -/
structure TangentPrimitiveContinuity {P : Type*} [TopologicalSpace P] (d : P → TorusLSVData) : Prop where
  density : TangentSpatialJetContinuity (fun p z => (d p).p z)
  variance : TangentSpatialJetContinuity (fun p z => (d p).V z)
  correlation : TangentSpatialJetContinuity (fun p z => (d p).rho z)
  localVariance : TangentSpatialJetContinuity (fun p z => (d p).a z.1)
  volatility : TangentSpatialJetContinuity (fun p z => (d p).eta z.2)
  drift : Continuous (fun w : P × Plane => (d w.1).b w.2.2)

/-- Continuous reparametrization preserves joint continuity of the
primitive spatial jets. -/
theorem TangentPrimitiveContinuity.pullback {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {d : P → TorusLSVData} (hd : TangentPrimitiveContinuity d) (f : Q → P) (hf : Continuous f) :
    TangentPrimitiveContinuity (fun q => d (f q)) :=
  ⟨hd.density.pullback f hf, hd.variance.pullback f hf, hd.correlation.pullback f hf,
    hd.localVariance.pullback f hf, hd.volatility.pullback f hf,
    hd.drift.comp ((hf.comp continuous_fst).prodMk continuous_snd)⟩

/-- The linear interpolation of all six primitive fields preserves joint
continuity of their spatial jets. -/
theorem TangentPrimitiveContinuity.interpolate {P : Type*} [TopologicalSpace P]
    {d : P → TorusLSVData} (hd : TangentPrimitiveContinuity d) :
    TangentPrimitiveContinuity (fun w : ↥(Icc (0 : ℝ) 1) × P => interpolateTangentReference w.1 (d w.2)) := by
  let Q := ↥(Icc (0 : ℝ) 1) × P
  let weight (q : Q) : ℝ := q.1
  have cw : Continuous weight := continuous_subtype_val.comp continuous_fst
  have w : TangentSpatialJetContinuity (fun (q : Q) (_ : Plane) => weight q) := TangentSpatialJetContinuity.const weight cw
  have cw' : Continuous (fun q : Q => 1 - weight q) := continuous_const.sub cw
  have w' : TangentSpatialJetContinuity (fun (q : Q) (_ : Plane) => 1 - weight q) := TangentSpatialJetContinuity.const _ cw'
  exact ⟨w'.add (w.mul (hd.density.pullback Prod.snd continuous_snd)),
    w'.add (w.mul (hd.variance.pullback Prod.snd continuous_snd)),
    w.mul (hd.correlation.pullback Prod.snd continuous_snd),
    w'.add (w.mul (hd.localVariance.pullback Prod.snd continuous_snd)),
    w'.add (w.mul (hd.volatility.pullback Prod.snd continuous_snd)),
    (cw.comp continuous_fst).mul (hd.drift.comp (continuous_fst.snd.prodMk continuous_snd))⟩

private theorem tangentPriceMarginalJet {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData) (L : ℝ)
    (hL : ∀ p, (d p).Ly = L) (hd : TangentPrimitiveContinuity d) :
    TangentSpatialJetContinuity (fun p z => (d p).q z.1) := by
  have e : (fun p (z : Plane) => (d p).q z.1) = fun p z => LSV.marginal L (d p).p z.1 := by
    funext p z
    rw [TorusLSVData.q, hL p]
  rw [e]
  exact hd.density.marginal L

/-- The conditional density has jointly continuous first spatial jets
whenever the primitive fields do. -/
theorem tangentConditionalDensity_jet_continuity {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData) (L : ℝ)
    (hL : ∀ p, (d p).Ly = L) (hd : TangentPrimitiveContinuity d) :
    TangentSpatialJetContinuity (fun p z => (d p).p z / (d p).q z.1) :=
  hd.density.div (tangentPriceMarginalJet d L hL hd) fun p z => ((d p).q_pos z.1).ne'

/-- The inverse reference conditional density and its two first spatial
derivatives are jointly continuous along the primitive path. -/
theorem tangentInverseFibreDensity_jet_continuity {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData) (L : ℝ)
    (hL : ∀ p, (d p).Ly = L) (hd : TangentPrimitiveContinuity d) :
    TangentSpatialJetContinuity (fun p z => tangentInverseFibreDensity (d p) z) :=
  (tangentPriceMarginalJet d L hL hd).div hd.density (fun p z => ((d p).pp z).ne')

/-- The variance ratio and mixed coefficient have jointly continuous spatial
jets along the primitive path. -/
theorem tangentVarianceRatio_and_mixedMultiplier_jet_continuity {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData) (L : ℝ)
    (hL : ∀ p, (d p).Ly = L) (hd : TangentPrimitiveContinuity d) :
    TangentSpatialJetContinuity (fun p z => (d p).w z) ∧
      TangentSpatialJetContinuity (fun p z => tangentMixedMultiplier (d p) z) := by
  have hq := tangentPriceMarginalJet d L hL hd
  have hr : TangentSpatialJetContinuity (fun p z => (d p).r z.1) := by
    have e : (fun p (z : Plane) => (d p).r z.1) = fun p z => LSV.marginal L (fun w => (d p).V w * (d p).p w) z.1 := by
      funext p z
      rw [TorusLSVData.r, hL p]
    rw [e]
    exact (hd.variance.mul hd.density).marginal L
  have hm : TangentSpatialJetContinuity (fun p z => (d p).M z.1) := hr.div hq (fun p z => ((d p).q_pos z.1).ne')
  have hw : TangentSpatialJetContinuity (fun p z => (d p).w z) := hd.variance.div hm (fun p z => ((d p).M_pos z.1).ne')
  have ha : TangentSpatialJetContinuity (fun p z => (d p).aw z) := hd.localVariance.mul hw
  have hsqrt : TangentSpatialJetContinuity (fun p z => Real.sqrt ((d p).aw z)) := ha.sqrt (fun p z => (d p).aw_pos z)
  have hC : TangentSpatialJetContinuity (fun p z => tangentMixedMultiplier (d p) z) := (hd.correlation.mul hsqrt).mul hd.volatility
  exact ⟨hw, hC⟩

/-- The coefficient continuity needed for the physical operator follows
from continuity of the primitive values and their spatial derivatives. -/
theorem continuous_tangentCurrentCoefficientVector {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData) (L : ℝ)
    (hL : ∀ p, (d p).Ly = L) (hd : TangentPrimitiveContinuity d) :
    Continuous (fun w : P × Plane => tangentCurrentCoefficientVector (d w.1) w.2) := by
  have hq := tangentPriceMarginalJet d L hL hd
  obtain ⟨hw, hC⟩ := tangentVarianceRatio_and_mixedMultiplier_jet_continuity d L hL hd
  have ha : TangentSpatialJetContinuity (fun p z => (d p).aw z) := hd.localVariance.mul hw
  have hP : TangentSpatialJetContinuity (fun p z => (d p).P z) := ha.mul hd.density
  have hCP := hC.mul hd.density
  have hη := hd.volatility.mul hd.volatility
  have hη₂ : TangentSpatialJetContinuity (fun p z => (d p).eta z.2 ^ 2) := by simpa only [pow_two] using hη
  have hk : TangentSpatialJetContinuity (fun p z => tangentMomentKernel (d p).Ly (d p).p (d p).V z) := by
    have hneg : TangentSpatialJetContinuity (fun (_ : P) (_ : Plane) => (-1 : ℝ)) := TangentSpatialJetContinuity.const _ continuous_const
    have hj := (hw.add hneg).div hq (fun p z => ((d p).q_pos z.1).ne')
    simpa only [tangentMomentKernel, classicalConditionalMoment, TorusLSVData.w, TorusLSVData.M,
      TorusLSVData.q, TorusLSVData.r, sub_eq_add_neg] using hj
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha.value.div_const 2
  · exact hC.value
  · exact hP.value.div_const 2
  · exact hk.value
  · exact hk.dx
  · exact ((ha.dx.add ha.value).div_const 2).add hC.dy
  · exact ((hP.dx.add hP.value).add hCP.dy).div_const 2
  · exact hη₂.value.div_const 2
  · exact (hη₂.dy.div_const 2).sub hd.drift

/-- On a compact parameter space, jointly continuous primitive jets give
a single bound for all the current coefficients on the unit cell. -/
theorem exists_uniform_tangentCurrentCoefficientBound {P : Type*} [TopologicalSpace P] [CompactSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P] (d : P → TorusLSVData) (L : ℝ)
    (hL : ∀ p, (d p).Ly = L) (hd : TangentPrimitiveContinuity d) :
    ∃ B, 0 ≤ B ∧ ∀ p, TangentCurrentCoefficientBound (d p) B := by
  have h := continuous_tangentCurrentCoefficientVector d L hL hd
  have compact : IsCompact ((univ : Set P) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn h.continuousOn
  have bound (p : P) (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (i : Fin 9) :
      |tangentCurrentCoefficientVector (d p) z i| ≤ max B 0 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (tangentCurrentCoefficientVector (d p) z) i).trans
      ((hB (p, z) ⟨mem_univ _, hz⟩).trans (le_max_left _ _))
  exact ⟨max B 0, le_max_right _ _, fun p => ⟨le_max_right _ _, fun z hz => bound p z hz 0,
    fun z hz => bound p z hz 1, fun z hz => bound p z hz 2, fun z hz => bound p z hz 3,
    fun z hz => bound p z hz 4, fun z hz => bound p z hz 5, fun z hz => bound p z hz 6,
    fun z hz => bound p z hz 7, fun z hz => bound p z hz 8⟩⟩

end DufetelleMath.MathematicalFinance
