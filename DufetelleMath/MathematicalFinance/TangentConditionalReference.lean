/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentEnergyContinuation

/-! The tangent currents are invariant under normalization in each price fibre. -/

open MeasureTheory Set LSV
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

/-- Replace the reference density by its conditional density in the factor.
All other primitive fields and the periods are retained. -/
def tangentConditionalReference (d : TorusLSVData) : TorusLSVData :=
  { d with
    p := fun z => d.p z / d.q z.1
    sp := d.sp.div (d.smooth_q.comp contDiff_fst) fun z => (d.q_pos z.1).ne'
    pp := fun z => div_pos (d.pp z) (d.q_pos z.1)
    per_p := d.per_p.div (periodic_liftX _ _ _ d.per_q) }

@[simp] theorem tangentConditionalReference_q (d : TorusLSVData) (x : ℝ) :
    (tangentConditionalReference d).q x = 1 := by
  change (∫ y in Icc 0 d.Ly, d.p (x,y) / d.q x) = 1
  rw [integral_div]
  exact div_self (d.q_pos x).ne'

theorem tangentConditionalReference_M (d : TorusLSVData) :
    (tangentConditionalReference d).M = d.M := by
  funext x
  rw [TorusLSVData.M, tangentConditionalReference_q, div_one]
  change (∫ y in Icc 0 d.Ly, d.V (x,y) * (d.p (x,y) / d.q x)) = d.M x
  simp_rw [← mul_div_assoc, integral_div]
  rfl

theorem tangentConditionalReference_aw (d : TorusLSVData) :
    (tangentConditionalReference d).aw = d.aw := by
  funext z
  change d.a z.1 * (d.V z / (tangentConditionalReference d).M z.1) =
    d.a z.1 * (d.V z / d.M z.1)
  rw [tangentConditionalReference_M]

private theorem tangentConditionalReference_momentDirection (d : TorusLSVData)
    (u : ℝ × ℝ → ℝ) (x : ℝ) :
    tangentMomentDirection d.Ly
        (tangentMomentKernel d.Ly (tangentConditionalReference d).p d.V) u x =
      d.q x * tangentMomentDirection d.Ly (tangentMomentKernel d.Ly d.p d.V) u x := by
  let D := tangentConditionalReference d
  let k := tangentMomentKernel d.Ly d.p d.V
  let k' := tangentMomentKernel d.Ly D.p d.V
  have hk (z : ℝ × ℝ) : k' z = d.q z.1 * k z := by
    change (d.V z / D.M z.1 - 1) / D.q z.1 =
      d.q z.1 * ((d.V z / d.M z.1 - 1) / d.q z.1)
    rw [tangentConditionalReference_M, tangentConditionalReference_q, div_one]
    field_simp [(d.q_pos z.1).ne']
  change (∫ y in Icc 0 d.Ly, k' (x,y) * u (x,y)) =
    d.q x * ∫ y in Icc 0 d.Ly, k (x,y) * u (x,y)
  simp_rw [hk, mul_assoc, integral_const_mul]

/-- Fibre rescaling of the reference does not change the diagonal or
crossed tangent flux, hence it preserves the complete price current. -/
theorem tangentConditionalReference_priceCurrent (d : TorusLSVData)
    (u : ℝ × ℝ → ℝ) :
    tangentPriceCurrent (tangentConditionalReference d) u = tangentPriceCurrent d u := by
  let D := tangentConditionalReference d
  let k := tangentMomentKernel d.Ly d.p d.V
  let k' := tangentMomentKernel d.Ly D.p d.V
  have mixed : tangentMixedMultiplier D = tangentMixedMultiplier d := by
    funext z
    unfold tangentMixedMultiplier
    rw [tangentConditionalReference_aw]
    rfl
  have diag : tangentDiagonalProfile d.Ly D.aw D.p k' u =
      tangentDiagonalProfile d.Ly d.aw d.p k u := by
    funext z
    unfold tangentDiagonalProfile
    rw [tangentConditionalReference_aw, tangentConditionalReference_momentDirection]
    change d.aw z * u z - d.aw z * (d.p z / d.q z.1) *
      (d.q z.1 * tangentMomentDirection d.Ly k u z.1) = _
    field_simp [(d.q_pos z.1).ne']
  have cross : tangentCrossedProfile d.Ly (tangentMixedMultiplier D) D.p k' u =
      tangentCrossedProfile d.Ly (tangentMixedMultiplier d) d.p k u := by
    funext z
    unfold tangentCrossedProfile
    rw [mixed, tangentConditionalReference_momentDirection]
    change tangentMixedMultiplier d z * u z - (tangentMixedMultiplier d z *
      (d.p z / d.q z.1) / 2) * (d.q z.1 * tangentMomentDirection d.Ly k u z.1) = _
    field_simp [(d.q_pos z.1).ne']
  funext z
  change (partialX (tangentDiagonalProfile d.Ly D.aw D.p k' u) z +
    tangentDiagonalProfile d.Ly D.aw D.p k' u z) / 2 +
      partialY (tangentCrossedProfile d.Ly (tangentMixedMultiplier D) D.p k' u) z = _
  rw [diag, cross]
  rfl

/-- The factor current uses the unchanged factor volatility and drift. -/
theorem tangentConditionalReference_factorCurrent (d : TorusLSVData)
    (u : ℝ × ℝ → ℝ) :
    tangentFactorCurrent (tangentConditionalReference d) u = tangentFactorCurrent d u := rfl

/-- Normalizing the reference retains joint continuity of the first
primitive spatial jets used in the energy equation. -/
theorem TangentPrimitiveContinuity.conditionalReference {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    {d : P → TorusLSVData} (hd : TangentPrimitiveContinuity d) (hy : ∀ p, (d p).Ly = 1) :
    TangentPrimitiveContinuity (fun p => tangentConditionalReference (d p)) := by
  exact ⟨tangentConditionalDensity_jet_continuity d 1 hy hd, hd.variance, hd.correlation,
    hd.localVariance, hd.volatility, hd.drift⟩

private abbrev endpoint : ↥(Icc (0 : ℝ) 1) := ⟨1, right_mem_Icc.mpr zero_le_one⟩

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- At the physical endpoint, the time regularity of the conditional
density suffices to obtain the bounded inverse at energy order. -/
theorem interpolatedTangentParabolicFamily_endpoint_isInvertible_of_conditional_derivative {T : ℝ}
    (hT : 0 ≤ T) (d : ↥(Icc 0 T) → TorusLSVData)
    (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1)
    (hd : TangentPrimitiveContinuity d)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t z, |(d t).rho z| ≤ ρmax)
    (π πdot : ℝ → ℝ × ℝ → ℝ)
    (hπ : ∀ (t : ↥(Icc 0 T)) z, π t.val z = (d t).p z / (d t).q z.1)
    {π₀ B : ℝ} (h₀ : 0 < π₀) (hlow : ∀ t ∈ Icc 0 T, ∀ z, π₀ ≤ π t z)
    (hπt : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (fun s => π s z) (πdot t z) t ∧ |πdot t z| ≤ B) :
    (interpolatedTangentParabolicFamily hT d hy hd endpoint).IsInvertible := by
  let I := ↥(Icc 0 T)
  let e (t : I) := tangentConditionalReference (d t)
  let he : TangentPrimitiveContinuity e := hd.conditionalReference hy
  let q (_ _ : ℝ) := (1 : ℝ)
  let dq (_ _ : ℝ) := (0 : ℝ)
  have eq (t : I) (x : ℝ) : q t.val x = (e t).q x := (tangentConditionalReference_q (d t) x).symm
  have ep (t : I) (z : ℝ × ℝ) : π t.val z = (e t).p z := hπ t z
  have qlow (t : ℝ) (_ : t ∈ Icc 0 T) (x : ℝ) : 1 ≤ q t x := le_rfl
  have hq (t : ℝ) (_ : t ∈ Icc 0 T) (x : ℝ) :
      HasDerivAt (fun r => q r x) (dq t x) t ∧ |dq t x| ≤ 0 :=
    ⟨hasDerivAt_const t 1, by simp only [dq, abs_zero, le_refl]⟩
  have hi := interpolatedTangentParabolicFamily_isInvertible_of_primitive_derivatives hT e hx hy he
    hρmax hρ q dq π πdot eq ep (q₀ := 1) (p₀ := π₀) (Bq := 0) (Bp := B)
    zero_lt_one h₀ qlow hlow hq hπt endpoint
  have same := interpolatedTangentParabolicFamily_one_eq_of_currents hT e d hx hy hx hy he hd
    (fun t u => tangentConditionalReference_priceCurrent (d t) u.val)
    (fun t u => tangentConditionalReference_factorCurrent (d t) u.val)
  exact same ▸ hi


end

end DufetelleMath.MathematicalFinance
