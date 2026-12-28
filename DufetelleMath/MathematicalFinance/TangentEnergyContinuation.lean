/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentTimeContinuation
import DufetelleMath.MathematicalFinance.TangentWeightedWeakForm

/-! Uniform periodic energy estimates and continuation for the physical tangent. -/

open LSV MeasureTheory Set LSV.CommonMarginal
open scoped NNReal ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

private abbrev H := periodicSobolevH1 1 1
private abbrev Cell := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
private abbrev ν := (cellMeasure 1).prod (cellMeasure 1)

private abbrev Dual := H →L[ℝ] ℝ
private abbrev Form := H →L[ℝ] Dual

local instance uniformEnergyFormNorm : NormedAddCommGroup Form :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ H (H →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance physicalWeightNorm : NormedAddCommGroup (H →L[ℝ] H) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ H H
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical weighted inequality gives a uniform value bound on the
zero-marginal energy graph along a compact path of reference data. -/
theorem exists_uniform_tangentParabolicFamily_zero_fibre_value_bound {P : Type*}
    [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    {T : ℝ} (hT : 0 ≤ T) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hc : Continuous (fun w : (P × ↥(Icc 0 T)) × ↥Cell =>
      tangentCurrentCoefficientVector (d w.1) w.2.val))
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1) (hd : TangentPrimitiveContinuity d)
    (g dg : P → ℝ → ℝ × ℝ → ℝ)
    (hg : ∀ p (t : ↥(Icc 0 T)) z, g p t.val z = tangentInverseFibreDensity (d (p, t)) z)
    {b ρmax a₀ m₀ η₀ Pmax M B W : ℝ} (hb : 0 ≤ b) (hρmax : ρmax < 1)
    (hρ : ∀ a z, |(d a).rho z| ≤ ρmax) (ha₀ : 0 < a₀) (hm₀ : 0 < m₀)
    (hη₀ : 0 < η₀) (hPmax : 0 < Pmax) (hW₀ : 0 ≤ W)
    (ha : ∀ a x, x ∈ Icc (0 : ℝ) 1 → a₀ ≤ (d a).a x)
    (hη : ∀ a y, y ∈ Icc (0 : ℝ) 1 → η₀ ≤ (d a).eta y)
    (hm : ∀ a z, z ∈ Cell → m₀ ≤ (d a).w z)
    (hπ : ∀ a z, z ∈ Cell → (d a).p z / (d a).q z.1 ≤ Pmax)
    (hM : ∀ a z, z ∈ Cell → |partialY (tangentMixedMultiplier (d a)) z| ≤ M)
    (hcoeff : ∀ a, TangentCurrentCoefficientBound (d a) B)
    (hW : ∀ a, ∀ᵐ z ∂rectangleMeasure 1 1, |tangentInverseFibreDensity (d a) z| ≤ W)
    (hWx : ∀ a, ∀ᵐ z ∂rectangleMeasure 1 1, |partialX (tangentInverseFibreDensity (d a)) z| ≤ W)
    (hWy : ∀ a, ∀ᵐ z ∂rectangleMeasure 1 1, |partialY (tangentInverseFibreDensity (d a)) z| ≤ W)
    (hdg : ∀ p s, s ∈ Icc 0 T → ∀ z, HasDerivAt (fun r => g p r z) (dg p s z) s)
    (hrel : ∀ p s, s ∈ Icc 0 T → ∀ z, dg p s z ≤ b * g p s z) :
    ∃ C : ℝ≥0, ∀ p (u : periodicEnergyGraph 1 1 T), periodicEnergyFibreProjection T u = 0 →
      ‖u.val.1‖ ≤ (C : ℝ) * ‖tangentParabolicFamily d hc hT p u‖ := by
  let _ : CompactSpace ↥(Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : LocallyCompactSpace ↥(Icc 0 T) := (isClosed_Icc : IsClosed (Icc 0 T)).locallyCompactSpace
  have weights := @exists_continuous_tangentSobolevWeight (P × ↥(Icc 0 T))
    inferInstance inferInstance inferInstance d hx hy hd
  obtain ⟨S, cS, hmass, rep⟩ := weights
  let n (a : P × ↥(Icc 0 T)) := ‖S a‖
  have cn : Continuous n := (continuous_norm (E := H →L[ℝ] H)).comp cS
  have rangeCompact : IsCompact (range n) := isCompact_range (f := n) cn
  have rangeBounded : BddAbove (range n) := IsCompact.bddAbove (α := ℝ) rangeCompact
  obtain ⟨L, hL⟩ := rangeBounded
  let L₀ : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  have hL₀ (a : P × ↥(Icc 0 T)) : ‖S a‖ ≤ (L₀ : ℝ) :=
    (show n a ≤ L from hL ⟨a, rfl⟩).trans (le_max_left _ _)
  let α := 1 - ρmax
  let γ := min (α * a₀ / 4 * (m₀ / (Pmax * m₀⁻¹))) (α / 2 * (η₀^2 / Pmax))
  let C₀ := m₀⁻¹ * M^2 / (α * a₀)
  let K := Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2)) +
    Real.sqrt (3 * (B^2 + B^2 * B^2)) + B
  let C₁ := 4 * W * K
  let C₂ := 2 * W
  let D := 2 * C₀ + 2 * C₁ + 2 * C₁^2 / γ + C₂
  let g₀ := 1 / Pmax
  let k := max 0 ((D + γ) / g₀)
  have hα : 0 < α := sub_pos.mpr hρmax
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hg₀ : 0 < g₀ := one_div_pos.mpr hPmax
  have hk : 0 ≤ k := le_max_left _ _
  have rate : D + γ ≤ k * g₀ := (div_le_iff₀ hg₀).mp (le_max_right _ _)
  have lower (a : P × ↥(Icc 0 T)) : ∀ᵐ z ∂ν, g₀ ≤ tangentInverseFibreDensity (d a) z := by
    have e : ν = rectangleMeasure 1 1 := by simp [ν, normalized_rectangle_measure]
    rw [e]
    filter_upwards [rectangleMeasure_ae_mem 1 1] with z hz
    have pos := div_pos ((d a).pp z) ((d a).q_pos z.1)
    have bound := one_div_le_one_div_of_le pos (hπ a z hz)
    simpa only [g₀, one_div, inv_div, tangentInverseFibreDensity] using bound
  let c := Real.exp (-(k + b) * T) * (γ / 2)
  have cpos : 0 < c := mul_pos (Real.exp_pos _) (half_pos hγ)
  refine ⟨⟨(L₀ : ℝ) / c, div_nonneg L₀.coe_nonneg cpos.le⟩, fun p u hu => ?_⟩
  let S₀ (t : ↥(Icc 0 T)) := S (p, t)
  have cS₀ : Continuous S₀ := cS.comp (continuous_const.prodMk continuous_id)
  let A := tangentSpatialTimePath d hc hT p
  let F := tangentParabolicFamily d hc hT p u
  have spatial (t : ℝ) (x : H) (hz : periodicSobolevFibreProjection x = 0) :
      γ * (‖x.val.2.1‖^2 + ‖x.val.2.2‖^2) ≤
        2 * A t x (S₀ (Analysis.clampTimeInterval hT t) x) + D * ‖x.val.1‖^2 := by
    let a := (p, Analysis.clampTimeInterval hT t)
    obtain ⟨w, wx, wy, weight, ew, ex, ey, eweight, eS⟩ := rep a
    have eqTest : S₀ (Analysis.clampTimeInterval hT t) x = periodicSobolevWeight w wx wy weight ew ex ey x :=
      congrArg (fun L : H →L[ℝ] H => L x) eS
    have eqA : A t = tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc a) := by
      change tangentSpatialTimePath d hc hT p t = _
      rw [tangentSpatialTimePath, Analysis.compactTimeOperatorPath_apply]
      rfl
    have est := tangent_weighted_spatial_energy (d a) (hx a) (hy a)
      (tangentCoefficientPath d hc a) (tangentCoefficientPath_eq_on_rectangle d hc a) x hz
      weight eweight w wx wy ew ex ey ρmax a₀ m₀ η₀ Pmax M B W hρmax (hρ a) ha₀ hm₀ hη₀ hPmax hW₀
      (ha a) (hη a) (hm a) (hπ a) (hM a) (hcoeff a) (hW a) (hWx a) (hWy a)
    have eqTested : A t x (S₀ (Analysis.clampTimeInterval hT t) x) =
        tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc a) x
          (periodicSobolevWeight w wx wy weight ew ex ey x) :=
      (congrArg (fun a : H →L[ℝ] (H →L[ℝ] ℝ) => a x (S₀ (Analysis.clampTimeInterval hT t) x)) eqA).trans
        (congrArg (fun v : H => tangentSpatialOperatorFromCoefficients (tangentCoefficientPath d hc a) x v) eqTest)
    exact est.trans_eq (congrArg (fun q : ℝ => 2 * q + D * ‖x.val.1‖^2) eqTested.symm)
  exact norm_tangent_zero_fibre_value_le_of_spatial hT (fun t => d (p,t)) A S₀ cS₀ L₀
    (fun s => hL₀ (p,s)) (fun s => hmass (p,s)) (g p) (dg p) (hg p) hb hk hγ rate (hdg p) (hrel p)
    (fun s => lower (p,s)) spatial u F ((periodicEnergyFibreProjection_eq_zero_iff_ae hT u).mp hu)
    (tangentParabolicFamily_coe d hc hT p u)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform marginal and zero-marginal estimates combine into a bound for
all fields on the common time-energy graph. -/
theorem exists_uniform_tangentParabolicFamily_bound {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {T : ℝ} (hT : 0 ≤ T) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hc : Continuous (fun w : (P × ↥(Icc 0 T)) × ↥Cell =>
      tangentCurrentCoefficientVector (d w.1) w.2.val))
    (Cₘ C₀ : ℝ≥0)
    (hMarginal : ∀ p (u : periodicEnergyGraph 1 1 T), ‖periodicEnergyFibreProjection T u‖ ≤ (Cₘ : ℝ) *
      ‖periodicLpFibreDualProjection T (tangentParabolicFamily d hc hT p u)‖)
    (hZero : ∀ p (u : periodicEnergyGraph 1 1 T), periodicEnergyFibreProjection T u = 0 →
      ‖u.val.1‖ ≤ (C₀ : ℝ) * ‖tangentParabolicFamily d hc hT p u‖) :
    ∃ C : ℝ≥0, ∀ p (u : periodicEnergyGraph 1 1 T), ‖u‖ ≤ (C : ℝ) * ‖tangentParabolicFamily d hc hT p u‖ := by
  let X := periodicEnergyGraph 1 1 T
  let Y := Lp Dual 2 (volume.restrict (Ioc 0 T))
  let _ : NormedAddCommGroup (X →L[ℝ] Y) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ X Y
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  let A : P → BoundedContinuousFunction ℝ Form := tangentSpatialTimePath d hc hT
  let B : P → X →L[ℝ] Y := tangentParabolicFamily d hc hT
  let n (p : P) : ℝ := ‖A p‖ + ‖B p‖
  have cA : Continuous A := continuous_tangentSpatialTimePath d hc hT
  have cB : Continuous B := continuous_tangentParabolicFamily d hc hT
  have cn : Continuous n := cA.norm.add cB.norm
  have rangeCompact : IsCompact (range n) := isCompact_range (f := n) cn
  have rangeBounded : BddAbove (range n) := IsCompact.bddAbove (α := ℝ) rangeCompact
  obtain ⟨N, hN⟩ := rangeBounded
  let D := max N 0
  have hD : 0 ≤ D := le_max_right _ _
  have size (p : P) : ‖A p‖ + ‖B p‖ ≤ D := (show n p ≤ N from hN ⟨p, rfl⟩).trans (le_max_left _ _)
  have sA (p : P) : ‖A p‖ ≤ D := (le_add_of_nonneg_right (norm_nonneg (B p))).trans (size p)
  have sB (p : P) : ‖B p‖ ≤ D := (le_add_of_nonneg_left (norm_nonneg (A p))).trans (size p)
  let C₁ := max (C₀ : ℝ) (1 + D * C₀)
  have hC₁ : 0 ≤ C₁ := C₀.coe_nonneg.trans (le_max_left _ _)
  let C := (Cₘ : ℝ) + C₁ * (1 + D * Cₘ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨⟨C, hC⟩, fun p u => ?_⟩
  let Q : X →L[ℝ] X := periodicEnergyFibreProjection T
  let v := Q u
  let w := u - v
  let F := B p u
  have hv : ‖v‖ ≤ (Cₘ : ℝ) * ‖F‖ := (hMarginal p u).trans
    (mul_le_mul_of_nonneg_left (norm_periodicLpFibreDualProjection_apply_le T F) Cₘ.coe_nonneg)
  have zero : Q w = 0 := (Q.map_sub u v).trans
    ((congrArg (v - ·) (periodicEnergyFibreProjection_idempotent T u)).trans (sub_self v))
  have hw : ‖w‖ ≤ C₁ * ‖B p w‖ := by
    have bound := @Analysis.norm_timeEnergyGraph_le_of_value_bound H Dual
      (inferInstanceAs (NormedAddCommGroup H)) (inferInstanceAs (NormedSpace ℝ H))
      (inferInstanceAs (NormedAddCommGroup Dual)) (inferInstanceAs (NormedSpace ℝ Dual))
      (volume.restrict (Ioc 0 T)) inferInstance inferInstance (periodicSobolevMass 1 1) 0 (A p) w
      (C := (C₀ : ℝ)) (hZero p w zero)
    have order : max (C₀ : ℝ) (1 + ‖A p‖ * C₀) ≤ C₁ :=
      max_le_max le_rfl (add_le_add_right (mul_le_mul_of_nonneg_right (sA p) C₀.coe_nonneg) 1)
    exact bound.trans (mul_le_mul_of_nonneg_right order (norm_nonneg (B p w)))
  have opv := @ContinuousLinearMap.le_opNorm ℝ ℝ X Y
    (inferInstanceAs (SeminormedAddCommGroup X)) (inferInstanceAs (SeminormedAddCommGroup Y))
    inferInstance inferInstance (inferInstanceAs (NormedSpace ℝ X))
    (inferInstanceAs (NormedSpace ℝ Y)) (RingHom.id ℝ) inferInstance (B p) v
  have source : ‖B p w‖ ≤ (1 + D * Cₘ) * ‖F‖ := by
    calc
      _ = ‖F - B p v‖ := congrArg (fun f : Y => ‖f‖) ((B p).map_sub u v)
      _ ≤ ‖F‖ + ‖B p v‖ := norm_sub_le _ _
      _ ≤ ‖F‖ + ‖B p‖ * ‖v‖ := add_le_add_right opv ‖F‖
      _ ≤ ‖F‖ + D * ((Cₘ : ℝ) * ‖F‖) := add_le_add_right
        (mul_le_mul (sB p) hv (norm_nonneg v) hD) _
      _ = _ := (by rw [add_mul, one_mul, mul_assoc])
  change ‖u‖ ≤ C * ‖F‖
  calc
    ‖u‖ = ‖v + w‖ := congrArg (fun x : X => ‖x‖) (by change u = v + (u - v); abel)
    _ ≤ ‖v‖ + ‖w‖ := norm_add_le _ _
    _ ≤ (Cₘ : ℝ) * ‖F‖ + C₁ * ((1 + D * Cₘ) * ‖F‖) :=
      add_le_add hv (hw.trans (mul_le_mul_of_nonneg_left source hC₁))
    _ = _ := ((add_mul (Cₘ : ℝ) (C₁ * (1 + D * Cₘ)) ‖F‖).trans
      (congrArg ((Cₘ : ℝ) * ‖F‖ + ·) (mul_assoc C₁ (1 + D * Cₘ) ‖F‖))).symm

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The uniform estimate on fields with zero marginal suffices for
continuation on the original interpolation. The scalar estimate supplies
uniform control of the complementary component. -/
theorem interpolatedTangentParabolicFamily_isInvertible_of_zero_fibre_value_bound {T : ℝ} (hT : 0 ≤ T)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d) {m K : ℝ} (hm : 0 < m)
    (ha : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, m ≤ (d t).a x / 2)
    (hb : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, |(deriv (d t).a x + (d t).a x) / 2| ≤ K)
    (C₀ : ℝ≥0)
    (hZero : ∀ θ (u : periodicEnergyGraph 1 1 T), periodicEnergyFibreProjection T u = 0 →
      ‖u.val.1‖ ≤ (C₀ : ℝ) * ‖interpolatedTangentParabolicFamily hT d hy hd θ u‖)
    (θ : ↥(Icc (0 : ℝ) 1)) : (interpolatedTangentParabolicFamily hT d hy hd θ).IsInvertible := by
  let P := ↥(Icc (0 : ℝ) 1)
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp isCompact_Icc
  let dθ (a : P × ↥(Icc 0 T)) := interpolateTangentReference a.1 (d a.2)
  have cθ : Continuous (fun w : (P × ↥(Icc 0 T)) × ↥Cell =>
      tangentCurrentCoefficientVector (dθ w.1) w.2.val) :=
    (continuous_tangentCurrentCoefficientVector dθ 1 (fun w => hy w.2)
      hd.interpolate).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have marginal := @exists_uniform_interpolatedTangent_marginal_bound T hT d hx hy hd m K hm ha hb
  obtain ⟨Cm, hMarginal⟩ := marginal
  have energy := @exists_uniform_tangentParabolicFamily_bound P inferInstance inferInstance T hT dθ cθ
    Cm C₀ hMarginal hZero
  obtain ⟨C, hbound⟩ := energy
  exact interpolatedTangentParabolicFamily_isInvertible_of_uniform_bound hT d hx hy hd C hbound θ

private abbrev Parameter := ↥(Icc (0 : ℝ) 1)

/-- Time derivatives of the primitive density and price marginal give a
common relative growth bound for the physical weights on the path. -/
theorem exists_interpolatedTangent_time_weight_of_primitive_derivatives {T : ℝ}
    (d : ↥(Icc 0 T) → TorusLSVData) (hy : ∀ t, (d t).Ly = 1)
    (q qdot : ℝ → ℝ → ℝ) (p pdot : ℝ → ℝ × ℝ → ℝ)
    (eq : ∀ t : ↥(Icc 0 T), ∀ x, q t.val x = (d t).q x)
    (ep : ∀ t : ↥(Icc 0 T), ∀ z, p t.val z = (d t).p z)
    {q₀ p₀ Bq Bp : ℝ} (hq₀ : 0 < q₀) (hp₀ : 0 < p₀)
    (qlow : ∀ t ∈ Icc 0 T, ∀ x, q₀ ≤ q t x) (plow : ∀ t ∈ Icc 0 T, ∀ z, p₀ ≤ p t z)
    (hq : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => q s x) (qdot t x) t ∧ |qdot t x| ≤ Bq)
    (hp : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (fun s => p s z) (pdot t z) t ∧ |pdot t z| ≤ Bp) :
    ∃ (g dg : Parameter → ℝ → ℝ × ℝ → ℝ),
      (∀ θ (t : ↥(Icc 0 T)) z, g θ t.val z = tangentInverseFibreDensity (interpolateTangentReference θ (d t)) z) ∧
      (∀ θ t, t ∈ Icc 0 T → ∀ z, HasDerivAt (fun s => g θ s z) (dg θ t z) t) ∧
      ∀ θ t, t ∈ Icc 0 T → ∀ z, dg θ t z ≤ (Bq / min 1 q₀ + Bp / min 1 p₀) * g θ t z := by
  let qθ (θ : Parameter) (t x : ℝ) := (1 - (θ : ℝ)) + (θ : ℝ) * q t x
  let pθ (θ : Parameter) (t : ℝ) (z : ℝ × ℝ) := (1 - (θ : ℝ)) + (θ : ℝ) * p t z
  let g (θ : Parameter) (t : ℝ) (z : ℝ × ℝ) := qθ θ t z.1 / pθ θ t z
  let dg (θ : Parameter) (t : ℝ) (z : ℝ × ℝ) :=
    g θ t z * ((θ : ℝ) * qdot t z.1 / qθ θ t z.1 - (θ : ℝ) * pdot t z / pθ θ t z)
  have exactQ (θ : Parameter) (t : ↥(Icc 0 T)) (x : ℝ) :
      qθ θ t.val x = (interpolateTangentReference θ (d t)).q x :=
    (congrArg (fun u : ℝ => (1 - (θ : ℝ)) + (θ : ℝ) * u) (eq t x)).trans
      (interpolateTangentReference_q θ (d t) (hy t) x).symm
  have exactP (θ : Parameter) (t : ↥(Icc 0 T)) (z : ℝ × ℝ) :
      pθ θ t.val z = (interpolateTangentReference θ (d t)).p z :=
    congrArg (fun u : ℝ => (1 - (θ : ℝ)) + (θ : ℝ) * u) (ep t z)
  refine ⟨g, dg, ?_, ?_, ?_⟩
  · intro θ t z
    exact congrArg₂ (· / ·) (exactQ θ t z.1) (exactP θ t z)
  · intro θ t ht z
    have nq : qθ θ t z.1 ≠ 0 := (exactQ θ ⟨t, ht⟩ z.1).trans_ne
      (((interpolateTangentReference θ (d ⟨t, ht⟩)).q_pos z.1).ne')
    have np : pθ θ t z ≠ 0 := (exactP θ ⟨t, ht⟩ z).trans_ne
      (((interpolateTangentReference θ (d ⟨t, ht⟩)).pp z).ne')
    exact hasDerivAt_interpolatedInverseFibreDensity (hq t ht z.1).1 (hp t ht z).1 nq np
  · intro θ t ht z
    exact interpolatedInverseFibreDensity_relative_le θ hq₀ hp₀ (qlow t ht z.1) (plow t ht z)
      (hq t ht z.1).2 (hp t ht z).2

private theorem exists_uniform_cell_abs_bound {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (f : P × (ℝ × ℝ) → ℝ) (hf : Continuous f) :
    ∃ B, 0 < B ∧ ∀ a z, z ∈ Cell → |f (a,z)| ≤ B := by
  let K := (univ : Set P) ×ˢ Cell
  have compact : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have continuousOnK : ContinuousOn f K := hf.continuousOn
  obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn (f := f) continuousOnK
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), fun a z hz => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hB (a,z) ⟨mem_univ _, hz⟩).trans (le_max_right _ _)

private theorem exists_uniform_cell_positive_lower {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (f : P → (ℝ × ℝ) → ℝ) (hf : Continuous (Function.uncurry f)) (hpos : ∀ a z, 0 < f a z) :
    ∃ b, 0 < b ∧ ∀ a z, z ∈ Cell → b ≤ f a z := by
  let K := (univ : Set P) ×ˢ Cell
  have compact : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have continuousOnK : ContinuousOn (Function.uncurry f) K := hf.continuousOn
  obtain ⟨b, hb, hmin⟩ := compact.exists_forall_le' continuousOnK (a := 0) (fun a _ => hpos a.1 a.2)
  exact ⟨b, hb, fun a z hz => hmin (a,z) ⟨mem_univ _, hz⟩⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a compact physical family, the primitive spatial continuity and
strict pointwise positivity provide the spatial constants of the
zero-marginal estimate. The time growth bound is supplied separately. -/
theorem exists_uniform_tangentParabolicFamily_zero_fibre_value_bound_of_relative_weight {P : Type*}
    [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    {T : ℝ} (hT : 0 ≤ T) (d : P × ↥(Icc 0 T) → TorusLSVData)
    (hc : Continuous (fun w : (P × ↥(Icc 0 T)) × ↥Cell =>
      tangentCurrentCoefficientVector (d w.1) w.2.val))
    (hx : ∀ a, (d a).Lx = 1) (hy : ∀ a, (d a).Ly = 1) (hd : TangentPrimitiveContinuity d)
    (g dg : P → ℝ → ℝ × ℝ → ℝ)
    (hg : ∀ p (t : ↥(Icc 0 T)) z, g p t.val z = tangentInverseFibreDensity (d (p, t)) z)
    {b ρmax : ℝ} (hb : 0 ≤ b) (hρmax : ρmax < 1) (hρ : ∀ a z, |(d a).rho z| ≤ ρmax)
    (hdg : ∀ p s, s ∈ Icc 0 T → ∀ z, HasDerivAt (fun r => g p r z) (dg p s z) s)
    (hrel : ∀ p s, s ∈ Icc 0 T → ∀ z, dg p s z ≤ b * g p s z) :
    ∃ C : ℝ≥0, ∀ p (u : periodicEnergyGraph 1 1 T), periodicEnergyFibreProjection T u = 0 →
      ‖u.val.1‖ ≤ (C : ℝ) * ‖tangentParabolicFamily d hc hT p u‖ := by
  let I := ↥(Icc 0 T)
  let compactI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : LocallyCompactSpace I := (isClosed_Icc : IsClosed (Icc 0 T)).locallyCompactSpace
  let Q := P × I
  have jets := @tangentVarianceRatio_and_mixedMultiplier_jet_continuity Q
    inferInstance inferInstance inferInstance d 1 hy hd
  have weight := @tangentInverseFibreDensity_jet_continuity Q inferInstance inferInstance inferInstance d 1 hy hd
  let aField (a : Q) (z : ℝ × ℝ) := (d a).a z.1
  have ca : Continuous (Function.uncurry aField) := hd.localVariance.value
  have pa (a : Q) (z : ℝ × ℝ) : 0 < aField a z := (d a).pa z.1
  let topQ : TopologicalSpace Q := inferInstanceAs (TopologicalSpace (P × I))
  let compactQ : @CompactSpace Q topQ := ⟨by
    have prod : IsCompact ((univ : Set P) ×ˢ (univ : Set I)) :=
      (isCompact_univ (X := P)).prod (@isCompact_univ I inferInstance compactI)
    simpa only [univ_prod_univ] using prod⟩
  have lowerA : ∃ m : ℝ, 0 < m ∧ ∀ (a : Q) (z : ℝ × ℝ), z ∈ Cell → m ≤ aField a z :=
    @exists_uniform_cell_positive_lower Q topQ compactQ aField ca pa
  obtain ⟨a₀, ha₀, ha⟩ := lowerA
  let etaField (a : Q) (z : ℝ × ℝ) := (d a).eta z.2
  have ce : Continuous (Function.uncurry etaField) := hd.volatility.value
  have pe (a : Q) (z : ℝ × ℝ) : 0 < etaField a z := (d a).peta z.2
  have lowerEta : ∃ m : ℝ, 0 < m ∧ ∀ (a : Q) (z : ℝ × ℝ), z ∈ Cell → m ≤ etaField a z :=
    @exists_uniform_cell_positive_lower Q topQ compactQ etaField ce pe
  obtain ⟨η₀, hη₀, hη⟩ := lowerEta
  let varianceRatio (a : Q) (z : ℝ × ℝ) := (d a).w z
  have cw : Continuous (Function.uncurry varianceRatio) := jets.1.value
  have pw (a : Q) (z : ℝ × ℝ) : 0 < varianceRatio a z := (d a).w_pos z
  have lowerRatio : ∃ m : ℝ, 0 < m ∧ ∀ (a : Q) (z : ℝ × ℝ), z ∈ Cell → m ≤ varianceRatio a z :=
    @exists_uniform_cell_positive_lower Q topQ compactQ varianceRatio cw pw
  obtain ⟨m₀, hm₀, hm⟩ := lowerRatio
  let gField : Q × (ℝ × ℝ) → ℝ := Function.uncurry (fun a z => tangentInverseFibreDensity (d a) z)
  have cg : Continuous gField := weight.value
  have invg : Continuous (fun w : Q × (ℝ × ℝ) => (gField w)⁻¹) := cg.inv₀
    (fun a => (div_pos ((d a.1).q_pos a.2.1) ((d a.1).pp a.2)).ne')
  have eqInv : (fun a : Q × (ℝ × ℝ) => (d a.1).p a.2 / (d a.1).q a.2.1) = fun a => (gField a)⁻¹ := by
    funext a
    change (d a.1).p a.2 / (d a.1).q a.2.1 = ((d a.1).q a.2.1 / (d a.1).p a.2)⁻¹
    exact (inv_div _ _).symm
  have cπ : Continuous (fun a : Q × (ℝ × ℝ) => (d a.1).p a.2 / (d a.1).q a.2.1) := eqInv.symm ▸ invg
  let πField (w : Q × (ℝ × ℝ)) := (d w.1).p w.2 / (d w.1).q w.2.1
  have πBound := @exists_uniform_cell_abs_bound Q topQ compactQ πField cπ
  obtain ⟨Pmax, hPmax, hπ⟩ := πBound
  let mField (w : Q × (ℝ × ℝ)) := partialY (tangentMixedMultiplier (d w.1)) w.2
  have cm : Continuous mField := jets.2.dy
  have mBound := @exists_uniform_cell_abs_bound Q topQ compactQ mField cm
  obtain ⟨M, _, hM⟩ := mBound
  have coefficientBound := @exists_uniform_tangentCurrentCoefficientBound Q
    topQ compactQ inferInstance inferInstance d 1 hy hd
  obtain ⟨B, _, hB⟩ := coefficientBound
  let gxField (w : Q × (ℝ × ℝ)) := partialX (tangentInverseFibreDensity (d w.1)) w.2
  let gyField (w : Q × (ℝ × ℝ)) := partialY (tangentInverseFibreDensity (d w.1)) w.2
  have cx : Continuous gxField := weight.dx
  have cy : Continuous gyField := weight.dy
  let weightSize (w : Q × (ℝ × ℝ)) := |gField w| + (|gxField w| + |gyField w|)
  have cs : Continuous weightSize := cg.abs.add (cx.abs.add cy.abs)
  have gBound : ∃ W : ℝ, 0 < W ∧ ∀ (a : Q) (z : ℝ × ℝ), z ∈ Cell → |weightSize (a,z)| ≤ W :=
    @exists_uniform_cell_abs_bound Q topQ compactQ weightSize cs
  obtain ⟨W, hW, hw⟩ := gBound
  have hz (a : Q) (z : ℝ × ℝ) (hz : z ∈ Cell) : weightSize (a,z) ≤ W := (le_abs_self _).trans (hw a z hz)
  have h₀ (a : Q) (z : ℝ × ℝ) (hc : z ∈ Cell) : |gField (a,z)| ≤ W :=
    (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hz a z hc)
  have hₓ (a : Q) (z : ℝ × ℝ) (hc : z ∈ Cell) : |gxField (a,z)| ≤ W :=
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_left (abs_nonneg _))).trans (hz a z hc)
  have hᵧ (a : Q) (z : ℝ × ℝ) (hc : z ∈ Cell) : |gyField (a,z)| ≤ W :=
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_left (abs_nonneg _))).trans (hz a z hc)
  have aeCell := rectangleMeasure_ae_mem 1 1
  exact @exists_uniform_tangentParabolicFamily_zero_fibre_value_bound P inferInstance inferInstance
    inferInstance inferInstance T hT d hc hx hy hd g dg hg b ρmax a₀ m₀ η₀ Pmax M B W
    hb hρmax hρ ha₀ hm₀ hη₀ hPmax hW.le
    (fun p x hx => ha p (x, 0) ⟨hx, left_mem_Icc.mpr zero_le_one⟩)
    (fun p y hy => hη p (0, y) ⟨left_mem_Icc.mpr zero_le_one, hy⟩)
    hm (fun p z hz => (le_abs_self _).trans (hπ p z hz)) hM hB
    (fun p => aeCell.mono fun z hz => h₀ p z hz)
    (fun p => aeCell.mono fun z hz => hₓ p z hz)
    (fun p => aeCell.mono fun z hz => hᵧ p z hz)
    hdg hrel

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The physical reference path is invertible at energy order when the
inverse conditional weights have a common relative time growth bound. -/
theorem interpolatedTangentParabolicFamily_isInvertible_of_relative_weight {T : ℝ} (hT : 0 ≤ T)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d) {ρmax b : ℝ}
    (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax) (hb : 0 ≤ b)
    (g dg : ↥(Icc (0 : ℝ) 1) → ℝ → ℝ × ℝ → ℝ)
    (hg : ∀ θ (t : ↥(Icc 0 T)) z, g θ t.val z = tangentInverseFibreDensity (interpolateTangentReference θ (d t)) z)
    (hdg : ∀ θ t, t ∈ Icc 0 T → ∀ z, HasDerivAt (fun s => g θ s z) (dg θ t z) t)
    (hrel : ∀ θ t, t ∈ Icc 0 T → ∀ z, dg θ t z ≤ b * g θ t z)
    (θ : ↥(Icc (0 : ℝ) 1)) : (interpolatedTangentParabolicFamily hT d hy hd θ).IsInvertible := by
  let P := ↥(Icc (0 : ℝ) 1)
  let I := ↥(Icc 0 T)
  let compactP : CompactSpace P := isCompact_iff_compactSpace.mp isCompact_Icc
  let compactI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : LocallyCompactSpace P := (isClosed_Icc : IsClosed (Icc (0 : ℝ) 1)).locallyCompactSpace
  let _ : LocallyCompactSpace I := (isClosed_Icc : IsClosed (Icc 0 T)).locallyCompactSpace
  let aField (t : I) (z : ℝ × ℝ) := (d t).a z.1
  have ca : Continuous (Function.uncurry aField) := hd.localVariance.value
  have pa (t : I) (z : ℝ × ℝ) : 0 < aField t z := (d t).pa z.1
  have lowerA := @exists_uniform_cell_positive_lower I inferInstance compactI aField ca pa
  obtain ⟨a₀, ha₀, ha⟩ := lowerA
  have edx : (fun w : I × (ℝ × ℝ) => deriv (d w.1).a w.2.1) =
      fun w => partialX (aField w.1) w.2 := by
    funext w
    exact (smooth_slice_derivative_x _ ((d w.1).sa.comp contDiff_fst) w.2.1 w.2.2).deriv
  have cdx : Continuous (fun w : I × (ℝ × ℝ) => deriv (d w.1).a w.2.1) := edx.symm ▸ hd.localVariance.dx
  let drift (w : I × (ℝ × ℝ)) := (deriv (d w.1).a w.2.1 + (d w.1).a w.2.1) / 2
  have cd : Continuous drift := (cdx.add ca).div_const 2
  have driftBound := @exists_uniform_cell_abs_bound I inferInstance compactI drift cd
  obtain ⟨K, _, hK⟩ := driftBound
  let dθ (a : P × I) := interpolateTangentReference a.1 (d a.2)
  have hdθ : TangentPrimitiveContinuity dθ := hd.interpolate
  have hyθ (a : P × I) : (dθ a).Ly = 1 := hy a.2
  have hxθ (a : P × I) : (dθ a).Lx = 1 := hx a.2
  have cθ : Continuous (fun w : (P × I) × ↥Cell =>
      tangentCurrentCoefficientVector (dθ w.1) w.2.val) :=
    (@continuous_tangentCurrentCoefficientVector (P × I) inferInstance inferInstance inferInstance dθ 1 hyθ hdθ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have rhoθ (a : P × I) (z : ℝ × ℝ) : |(dθ a).rho z| ≤ ρmax :=
    interpolateTangentReference_rho_le a.1 (d a.2) (hρ a.2 z)
  have kernel := @exists_uniform_tangentParabolicFamily_zero_fibre_value_bound_of_relative_weight P
    inferInstance compactP inferInstance inferInstance T hT dθ cθ hxθ hyθ hdθ
    g dg hg b ρmax hb hρmax rhoθ hdg hrel
  obtain ⟨C₀, hZero⟩ := kernel
  exact @interpolatedTangentParabolicFamily_isInvertible_of_zero_fibre_value_bound T hT d hx hy hd
    (a₀ / 2) K (half_pos ha₀)
    (fun t x hx => div_le_div_of_nonneg_right (ha t (x,0) ⟨hx, left_mem_Icc.mpr zero_le_one⟩) (by norm_num))
    (fun t x hx => hK t (x,0) ⟨hx, left_mem_Icc.mpr zero_le_one⟩) C₀ hZero θ

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the unit torus the primitive interpolation has a bounded inverse
at energy order for a smooth positive reference with uniformly bounded
time derivatives of the density and its price marginal. -/
theorem interpolatedTangentParabolicFamily_isInvertible_of_primitive_derivatives {T : ℝ} (hT : 0 ≤ T)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d) {ρmax : ℝ}
    (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax)
    (q qdot : ℝ → ℝ → ℝ) (p pdot : ℝ → ℝ × ℝ → ℝ)
    (eq : ∀ t : ↥(Icc 0 T), ∀ x, q t.val x = (d t).q x)
    (ep : ∀ t : ↥(Icc 0 T), ∀ z, p t.val z = (d t).p z)
    {q₀ p₀ Bq Bp : ℝ} (hq₀ : 0 < q₀) (hp₀ : 0 < p₀)
    (qlow : ∀ t ∈ Icc 0 T, ∀ x, q₀ ≤ q t x) (plow : ∀ t ∈ Icc 0 T, ∀ z, p₀ ≤ p t z)
    (hq : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => q s x) (qdot t x) t ∧ |qdot t x| ≤ Bq)
    (hp : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (fun s => p s z) (pdot t z) t ∧ |pdot t z| ≤ Bp)
    (θ : Parameter) : (interpolatedTangentParabolicFamily hT d hy hd θ).IsInvertible := by
  have t₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hBq : 0 ≤ Bq := (abs_nonneg _).trans (hq 0 t₀ 0).2
  have hBp : 0 ≤ Bp := (abs_nonneg _).trans (hp 0 t₀ (0,0)).2
  have bpos : 0 ≤ Bq / min 1 q₀ + Bp / min 1 p₀ :=
    add_nonneg (div_nonneg hBq (lt_min zero_lt_one hq₀).le) (div_nonneg hBp (lt_min zero_lt_one hp₀).le)
  have temporal := @exists_interpolatedTangent_time_weight_of_primitive_derivatives T d hy q qdot p pdot eq ep
    q₀ p₀ Bq Bp hq₀ hp₀ qlow plow hq hp
  obtain ⟨g, dg, exactWeight, gDeriv, gBound⟩ := temporal
  exact interpolatedTangentParabolicFamily_isInvertible_of_relative_weight hT d hx hy hd
    hρmax hρ bpos g dg exactWeight gDeriv gBound θ

/-- A positive conditional density bounded away from zero gives a
relative growth bound for its reciprocal from its own time derivative. -/
theorem hasDerivAt_inverseDensity_relative_le {π : ℝ → ℝ} {t dπ π₀ B : ℝ}
    (hπ : HasDerivAt π dπ t) (h₀ : 0 < π₀) (hlow : π₀ ≤ π t) (habs : |dπ| ≤ B) :
    HasDerivAt (fun s => (π s)⁻¹) (-dπ / (π t)^2) t ∧
      -dπ / (π t)^2 ≤ (B / π₀) * (π t)⁻¹ := by
  have ppos : 0 < π t := h₀.trans_le hlow
  refine ⟨hπ.inv ppos.ne', ?_⟩
  calc
    -dπ / (π t)^2 ≤ B / (π t)^2 :=
      div_le_div_of_nonneg_right ((neg_le_abs _).trans habs) (sq_nonneg _)
    _ = (B / π t) * (π t)⁻¹ := by rw [pow_two, div_mul_eq_div_div, div_eq_mul_inv (B / π t)]
    _ ≤ (B / π₀) * (π t)⁻¹ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ((abs_nonneg _).trans habs) h₀ hlow)
        (inv_nonneg.mpr ppos.le)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The energy lower bound at the final physical reference uses only the
reference conditional density and its time derivative for the time weight.
The resulting bound on the inverse is independent of the bounds used at
intermediate parameters for continuation. -/
theorem exists_interpolatedTangentParabolicFamily_endpoint_inverse_bound {T : ℝ} (hT : 0 ≤ T)
    (d : ↥(Icc 0 T) → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d) {ρmax π₀ B : ℝ}
    (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax)
    (π πdot : ℝ → ℝ × ℝ → ℝ)
    (hπ : ∀ (t : ↥(Icc 0 T)) z, π t.val z = (d t).p z / (d t).q z.1)
    (h₀ : 0 < π₀) (hlow : ∀ t ∈ Icc 0 T, ∀ z, π₀ ≤ π t z)
    (hπt : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (fun s => π s z) (πdot t z) t ∧ |πdot t z| ≤ B)
    {m K : ℝ} (hm : 0 < m)
    (ha : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, m ≤ (d t).a x / 2)
    (hb : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, |(deriv (d t).a x + (d t).a x) / 2| ≤ K) :
    let A := interpolatedTangentParabolicFamily hT d hy hd ⟨1, right_mem_Icc.mpr zero_le_one⟩
    ∃ C : ℝ≥0, (∀ (u : periodicEnergyGraph 1 1 T), ‖u‖ ≤ (C : ℝ) * ‖A u‖) ∧
      (A.IsInvertible → ∀ y : Lp Dual 2 (volume.restrict (Ioc 0 T)), ‖A.inverse y‖ ≤ (C : ℝ) * ‖y‖) := by
  intro A
  let I := ↥(Icc 0 T)
  let _ : LocallyCompactSpace I := (isClosed_Icc : IsClosed (Icc 0 T)).locallyCompactSpace
  let d₁ (a : Unit × I) := d a.2
  have hd₁ : TangentPrimitiveContinuity d₁ := hd.pullback Prod.snd continuous_snd
  have hx₁ (a : Unit × I) : (d₁ a).Lx = 1 := hx a.2
  have hy₁ (a : Unit × I) : (d₁ a).Ly = 1 := hy a.2
  have c₁ : Continuous (fun w : (Unit × I) × ↥Cell =>
      tangentCurrentCoefficientVector (d₁ w.1) w.2.val) :=
    (@continuous_tangentCurrentCoefficientVector (Unit × I) inferInstance inferInstance inferInstance d₁ 1 hy₁ hd₁).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let P := Parameter
  let _ : LocallyCompactSpace P := (isClosed_Icc : IsClosed (Icc (0 : ℝ) 1)).locallyCompactSpace
  let dθ (a : P × I) := interpolateTangentReference a.1 (d a.2)
  have hxθ (a : P × I) : (dθ a).Lx = 1 := hx a.2
  have hyθ (a : P × I) : (dθ a).Ly = 1 := hy a.2
  have cθ : Continuous (fun w : (P × I) × ↥Cell =>
      tangentCurrentCoefficientVector (dθ w.1) w.2.val) :=
    (@continuous_tangentCurrentCoefficientVector (P × I) inferInstance inferInstance inferInstance dθ 1 hyθ hd.interpolate).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let θ₁ : P := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have same : A = tangentParabolicFamily d₁ c₁ hT () :=
    @tangentParabolicFamily_eq_of_slice P Unit inferInstance inferInstance T hT dθ d₁ cθ c₁
      hxθ hyθ hx₁ hy₁ θ₁ () (fun s => interpolateTangentReference_one (d s))
  let g (_ : Unit) (t : ℝ) (z : ℝ × ℝ) := (π t z)⁻¹
  let dg (_ : Unit) (t : ℝ) (z : ℝ × ℝ) := -πdot t z / (π t z)^2
  have exactG (p : Unit) (t : I) (z : ℝ × ℝ) : g p t.val z = tangentInverseFibreDensity (d₁ (p,t)) z := by
    change (π t.val z)⁻¹ = (d t).q z.1 / (d t).p z
    rw [hπ t z, inv_div]
  have growth (p : Unit) (t : ℝ) (ht : t ∈ Icc 0 T) (z : ℝ × ℝ) :
      HasDerivAt (fun s => g p s z) (dg p t z) t ∧ dg p t z ≤ (B / π₀) * g p t z :=
    hasDerivAt_inverseDensity_relative_le (hπt t ht z).1 h₀ (hlow t ht z) (hπt t ht z).2
  have hB : 0 ≤ B := (abs_nonneg _).trans (hπt 0 (left_mem_Icc.mpr hT) (0,0)).2
  have kernel := @exists_uniform_tangentParabolicFamily_zero_fibre_value_bound_of_relative_weight Unit
    inferInstance inferInstance inferInstance inferInstance T hT d₁ c₁ hx₁ hy₁ hd₁
    g dg exactG (B / π₀) ρmax (div_nonneg hB h₀.le) hρmax (fun a z => hρ a.2 z)
    (fun p t ht z => (growth p t ht z).1) (fun p t ht z => (growth p t ht z).2)
  obtain ⟨C₀, hZero⟩ := kernel
  have marginal := @exists_uniform_tangentParabolicFamily_marginal_bound Unit inferInstance inferInstance
    T hT d₁ c₁ hx₁ hy₁ m K hm (fun _ => ha) (fun _ => hb)
  obtain ⟨Cm, hMarginal⟩ := marginal
  have bound := @exists_uniform_tangentParabolicFamily_bound Unit inferInstance inferInstance
    T hT d₁ c₁ Cm C₀ hMarginal hZero
  obtain ⟨C, hbound⟩ := bound
  have hA (u : periodicEnergyGraph 1 1 T) : ‖u‖ ≤ (C : ℝ) * ‖A u‖ := by
    have e := congrArg (fun L : periodicEnergyGraph 1 1 T →L[ℝ] Lp Dual 2 (volume.restrict (Ioc 0 T)) =>
      (C : ℝ) * ‖L u‖) same
    exact (hbound () u).trans_eq e.symm
  refine ⟨C, hA, fun hi y => ?_⟩
  simpa only [hi.self_apply_inverse] using hA (A.inverse y)

end
end DufetelleMath.MathematicalFinance
