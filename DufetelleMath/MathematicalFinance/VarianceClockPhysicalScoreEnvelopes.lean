/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.UniformFiniteMomentEnvelope
import DufetelleMath.MathematicalFinance.VarianceClockAffineHeightCellBudgets
import DufetelleMath.MathematicalFinance.VarianceClockTerminalJetTransfer

/-! Common moment envelopes for physical variance-clock score jets. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

/-- The occupation polynomials in the actual height-jet bounds have
common coefficients of all finite moments. The direction enters only
through the linear and quadratic envelope sizes. -/
theorem varianceClock_height_jet_uniform_envelopes
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Cp Cy G H W D₁ : Ω → ℝ) (d P Y Q R S : E → Ω → ℝ) (B L K M : ℝ)
    (hCp : HasAllFiniteMoments μ Cp) (hCy : HasAllFiniteMoments μ Cy)
    (hG : HasAllFiniteMoments μ G) (hH : HasAllFiniteMoments μ H)
    (hW : HasAllFiniteMoments μ W) (hD₁ : HasAllFiniteMoments μ D₁)
    (hMeas : ∀ k, AEStronglyMeasurable (P k) μ ∧ AEStronglyMeasurable (Y k) μ ∧
      AEStronglyMeasurable (Q k) μ ∧ AEStronglyMeasurable (R k) μ ∧ AEStronglyMeasurable (S k) μ) :
    let Cq := fun w => K*(Cp w)^2*W w+2*L*Cp w*D₁ w+2*B
    let Cr := fun w => (2*K*Cp w*Cy w+(M*(Cp w)^2+K*Cq w)*G w)*W w+
      (2*L*Cy w+2*K*Cp w*G w)*D₁ w+2*L*G w
    let Cs := fun w => (2*K*G w*Cy w+(M*(G w)^2+K*H w)*Cp w)*W w+
      (K*(G w)^2+L*H w)*D₁ w
    (∀ k, ∀ᵐ w ∂μ, |P k w| ≤ Cp w*d k w ∧ |Y k w| ≤ Cy w*d k w ∧
      |Q k w| ≤ Cq w*(d k w)^2 ∧ |R k w| ≤ Cr w*(d k w)^2 ∧ |S k w| ≤ Cs w*d k w) →
    UniformFiniteMomentEnvelope μ d P ∧ UniformFiniteMomentEnvelope μ d Y ∧
      UniformFiniteMomentEnvelope μ d S ∧ UniformFiniteMomentEnvelope μ (d*d) Q ∧
      UniformFiniteMomentEnvelope μ (d*d) R := by
  intro Cq Cr Cs hBound
  have hK := HasAllFiniteMoments.const (μ := μ) K
  have hM := HasAllFiniteMoments.const (μ := μ) M
  have hL := HasAllFiniteMoments.const (μ := μ) L
  have hKL := HasAllFiniteMoments.const (μ := μ) (2*K)
  have hLL := HasAllFiniteMoments.const (μ := μ) (2*L)
  have hCq : HasAllFiniteMoments μ Cq :=
    (((hK.mul (hCp.pow 2)).mul hW).add ((hLL.mul hCp).mul hD₁)).add (HasAllFiniteMoments.const (2*B))
  have hCr : HasAllFiniteMoments μ Cr := (
    ((((hKL.mul hCp).mul hCy).add (((hM.mul (hCp.pow 2)).add (hK.mul hCq)).mul hG)).mul hW).add
      (((hLL.mul hCy).add ((hKL.mul hCp).mul hG)).mul hD₁)).add (hLL.mul hG)
  have hCs : HasAllFiniteMoments μ Cs :=
    ((((hKL.mul hG).mul hCy).add (((hM.mul (hG.pow 2)).add (hK.mul hH)).mul hCp)).mul hW).add
      (((hK.mul (hG.pow 2)).add (hL.mul hH)).mul hD₁)
  have hAbs (c z : ℝ) : c*z ≤ |c| * |z| := by rw [← abs_mul]; exact le_abs_self _
  refine ⟨⟨Cp,hCp,fun k => ⟨(hMeas k).1,(hBound k).mono (fun w h => h.1.trans (hAbs _ _))⟩⟩,
    ⟨Cy,hCy,fun k => ⟨(hMeas k).2.1,(hBound k).mono (fun w h => h.2.1.trans (hAbs _ _))⟩⟩,
    ⟨Cs,hCs,fun k => ⟨(hMeas k).2.2.2.2,(hBound k).mono (fun w h => h.2.2.2.2.trans (hAbs _ _))⟩⟩,
    ⟨Cq,hCq,fun k => ⟨(hMeas k).2.2.1,(hBound k).mono (fun w h => ?_)⟩⟩,
    ⟨Cr,hCr,fun k => ⟨(hMeas k).2.2.2.1,(hBound k).mono (fun w h => ?_)⟩⟩⟩
  · change |Q k w| ≤ |Cq w| * |d k w*d k w|
    rw [← sq]
    exact h.2.2.1.trans (hAbs _ _)
  · change |R k w| ≤ |Cr w| * |d k w*d k w|
    rw [← sq]
    exact h.2.2.2.1.trans (hAbs _ _)

/-- The physical Jacobian bounds give common moment envelopes for its
reciprocal and the next two Gaussian derivatives, uniformly over the
parameters and the entering histories. -/
theorem varianceClock_reserved_uniform_spatial_jet_envelopes
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A W : Ω → ℝ) (J J₁ J₂ : E → Ω → ℝ)
    (hA : HasAllFiniteMoments μ A) (hA₀ : ∀ᵐ w ∂μ, 0 < A w)
    (hSqrt : HasAllFiniteMoments μ (fun w => Real.sqrt (A w)))
    (hInv : HasAllFiniteMoments μ (fun w => (Real.sqrt (A w))⁻¹))
    (hW : HasAllFiniteMoments μ W) {lo C U L₂ L₃ : ℝ} (hlo : 0 < lo) (hC : 0 ≤ C)
    (hmJ : ∀ k, AEStronglyMeasurable (J k) μ) (hmJ₁ : ∀ k, AEStronglyMeasurable (J₁ k) μ)
    (hmJ₂ : ∀ k, AEStronglyMeasurable (J₂ k) μ) :
    let B₁ := fun z => U*Real.sqrt (A z)
    let B₂ := fun z => (U^2*L₂*(B₁ z)^2)*W z
    let B₃ := fun z => (U^2*(L₃*(B₁ z)^3+3*L₂*B₁ z*B₂ z))*W z
    (∀ k, ∀ᵐ w ∂μ, lo*Real.sqrt (A w)/(1+C*A w) ≤ J k w ∧ |J₁ k w| ≤ B₂ w ∧ |J₂ k w| ≤ B₃ w) →
    UniformFiniteMomentEnvelope μ 1 (fun k w => (J k w)⁻¹) ∧
      UniformFiniteMomentEnvelope μ 1 J₁ ∧ UniformFiniteMomentEnvelope μ 1 J₂ := by
  intro B₁ B₂ B₃ hB
  let invBound := fun w => (1+C*A w)*(lo⁻¹*(Real.sqrt (A w))⁻¹)
  have hI : HasAllFiniteMoments μ invBound := ((HasAllFiniteMoments.const 1).add
    ((HasAllFiniteMoments.const C).mul hA)).mul ((HasAllFiniteMoments.const lo⁻¹).mul hInv)
  have h₁ : HasAllFiniteMoments μ B₁ := (HasAllFiniteMoments.const U).mul hSqrt
  have h₂ : HasAllFiniteMoments μ B₂ :=
    ((HasAllFiniteMoments.const (U^2*L₂)).mul (h₁.pow 2)).mul hW
  have h₃ : HasAllFiniteMoments μ B₃ :=
    ((HasAllFiniteMoments.const (U^2)).mul
      (((HasAllFiniteMoments.const L₃).mul (h₁.pow 3)).add
        (((HasAllFiniteMoments.const (3*L₂)).mul h₁).mul h₂))).mul hW
  refine ⟨⟨invBound,hI,fun k => ⟨(hmJ k).aemeasurable.inv.aestronglyMeasurable,?_⟩⟩,
    ⟨B₂,h₂,fun k => ⟨hmJ₁ k,(hB k).mono (fun w hw => ?_)⟩⟩,
    ⟨B₃,h₃,fun k => ⟨hmJ₂ k,(hB k).mono (fun w hw => ?_)⟩⟩⟩
  · filter_upwards [hA₀,hB k] with w hAw hw
    have hS : 0 < Real.sqrt (A w) := Real.sqrt_pos.2 hAw
    have hD : 0 < 1+C*A w := by positivity
    have hB₀ : 0 < lo*Real.sqrt (A w)/(1+C*A w) := div_pos (mul_pos hlo hS) hD
    have hJ₀ : 0 < J k w := hB₀.trans_le hw.1
    have he : (lo*Real.sqrt (A w)/(1+C*A w))⁻¹ = invBound w := by
      rw [inv_div,div_eq_mul_inv,mul_inv]
    change |(J k w)⁻¹| ≤ |invBound w| * |(1 : ℝ)|
    rw [abs_of_pos (inv_pos.mpr hJ₀),abs_one,mul_one]
    exact ((inv_le_inv₀ hJ₀ hB₀).2 hw.1).trans (he.le.trans (le_abs_self _))
  · change |J₁ k w| ≤ |B₂ w| * |(1 : ℝ)|
    simpa only [abs_one,mul_one] using hw.2.1.trans (le_abs_self _)
  · change |J₂ k w| ≤ |B₃ w| * |(1 : ℝ)|
    simpa only [abs_one,mul_one] using hw.2.2.trans (le_abs_self _)

/-- Affine reference cells transfer their pathwise bounds to uniform
moment envelopes under the physical sampling law. The frozen clocks
are common to the directions, while the entering state may vary. -/
theorem varianceClock_affine_reference_uniform_height_jet_envelopes
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 ≤ T)
    (u input noise : E → Ω → C(Icc (0 : ℝ) T,ℝ)) (k : E → C(Icc (0 : ℝ) T,ℝ))
    (q V : Ω → C(Icc (0 : ℝ) T,ℝ)) (g : Ω → ℝ)
    (hq : ∀ w r, 0 ≤ q w r) (hV : ∀ w r, 0 ≤ V w r)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hSign : ∀ x, 0 ≤ deriv a x)
    {U B L K M : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hu : ∀ e w r, |u e w r| ≤ U)
    (hDrv : ∀ x, |a x| ≤ B ∧ |deriv a x| ≤ L ∧
      |deriv (deriv a) x| ≤ K ∧ |deriv (deriv (deriv a)) x| ≤ M)
    (P Y Q R S : E → Ω → ℝ)
    (hMJets : ∀ e, AEStronglyMeasurable (P e) μ ∧ AEStronglyMeasurable (Y e) μ ∧
      AEStronglyMeasurable (Q e) μ ∧ AEStronglyMeasurable (R e) μ ∧ AEStronglyMeasurable (S e) μ) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let tT : I := ⟨T,hT,le_rfl⟩
    let A := fun w => ∫ r in (0 : ℝ)..T,q w (cl r)
    let V₁ := fun w => ∫ r in (0 : ℝ)..T,V w (cl r)
    let V₂ := fun w => Real.sqrt (∫ r in (0 : ℝ)..T,(V w (cl r))^2)
    let Q₂ := fun w => Real.sqrt (∫ r in (0 : ℝ)..T,(q w (cl r))^2)
    let κ := fun e => Real.sqrt (∫ r in (0 : ℝ)..T,(k e (cl r))^2)
    let Ak := fun e w => ∫ r in (0 : ℝ)..T,(k e (cl r))^2*V w (cl r)
    let load := fun w (v : C(I,ℝ)) (s : I) =>
      (∫ r in (0 : ℝ)..s.val,v (cl r)*q w (cl r))/Real.sqrt (A w)
    let impulse := fun e w => (Real.sqrt (A w))⁻¹ • timePrimitiveContinuousMap hT (q w*k e)
    let d := fun e w => ‖noise e w+g w • impulse e w‖+κ e+Real.sqrt (Ak e w)
    (∀ᵐ w ∂μ, 0 < A w) →
    HasAllFiniteMoments μ (fun w => Real.sqrt (A w)) →
    HasAllFiniteMoments μ (fun w => (Real.sqrt (A w))⁻¹) →
    HasAllFiniteMoments μ V₁ → HasAllFiniteMoments μ V₂ → HasAllFiniteMoments μ Q₂ →
    (∀ e, ∀ᵐ w ∂μ, ∃ X : ℝ × ℝ → C(I,ℝ), ContDiff ℝ 3 X ∧
      (∀ θ z t, X (θ,z) t = input e w t+θ*noise e w t+z*load w (u e w+θ • k e) t-
        ∫ r in (0 : ℝ)..t.val,((u e w+θ • k e) (cl r))^2*V w (cl r)*a (X (θ,z) (cl r))) ∧
      let Dh := fun H : ℝ × ℝ → C(I,ℝ) => fun z => fderiv ℝ H z ((1 : ℝ),0)
      let Dg := fun H : ℝ × ℝ → C(I,ℝ) => fun z => fderiv ℝ H z ((0 : ℝ),1)
      let p := ((0 : ℝ),g w)
      P e w = Dh X p tT ∧ Y e w = Dh (Dg X) p tT ∧ Q e w = Dh (Dh X) p tT ∧
      R e w = Dh (Dh (Dg X)) p tT ∧ S e w = Dg (Dg (Dh X)) p tT) →
    UniformFiniteMomentEnvelope μ d P ∧ UniformFiniteMomentEnvelope μ d Y ∧
      UniformFiniteMomentEnvelope μ d S ∧ UniformFiniteMomentEnvelope μ (d*d) Q ∧
      UniformFiniteMomentEnvelope μ (d*d) R := by
  intro I cl tT A V₁ V₂ Q₂ κ Ak load impulse d hA hSqrt hInv hV₁ hV₂ hQ₂ hRef
  let W := fun w => U^2*V₁ w
  let D₁ := fun w => 2*U*V₂ w
  let G₀ := fun w => U*Real.sqrt (A w)
  let H₀ := fun w => K*(G₀ w)^2*W w
  let Cp := fun w => 2+4*U*B*V₂ w
  let Cy := fun w => (Real.sqrt (A w))⁻¹*Q₂ w+2*U*L*G₀ w*V₂ w+U^2*K*Cp w*G₀ w*V₁ w
  have hW : HasAllFiniteMoments μ W := (HasAllFiniteMoments.const (U^2)).mul hV₁
  have hD₁ : HasAllFiniteMoments μ D₁ := (HasAllFiniteMoments.const (2*U)).mul hV₂
  have hG₀ : HasAllFiniteMoments μ G₀ := (HasAllFiniteMoments.const U).mul hSqrt
  have hH₀ : HasAllFiniteMoments μ H₀ := ((HasAllFiniteMoments.const K).mul (hG₀.pow 2)).mul hW
  have hCp : HasAllFiniteMoments μ Cp :=
    (HasAllFiniteMoments.const 2).add ((HasAllFiniteMoments.const (4*U*B)).mul hV₂)
  have hCy : HasAllFiniteMoments μ Cy := ((hInv.mul hQ₂).add
    (((HasAllFiniteMoments.const (2*U*L)).mul hG₀).mul hV₂)).add
      ((((HasAllFiniteMoments.const (U^2*K)).mul hCp).mul hG₀).mul hV₁)
  refine varianceClock_height_jet_uniform_envelopes μ Cp Cy G₀ H₀ W D₁ d P Y Q R S B L K M
    hCp hCy hG₀ hH₀ hW hD₁ hMJets (fun e => ?_)
  filter_upwards [hA,hRef e] with w hAw hRefw
  obtain ⟨X,hXC,hX,hP,hY,hQ,hR,hS⟩ := hRefw
  have hh := varianceClock_affine_height_cell_partial_budgets hT (u e w) (k e) (q w) (V w) (input e w)
    (noise e w) X ha hXC hSign (hV w) (hq w) hU hB hL hK hM (hu e w) hDrv hAw hX (g w) tT
  rw [hP,hY,hQ,hR,hS]
  exact hh

/-- Smooth reserved cells on a physical affine line have all eight
terminal jet envelopes as soon as their clock and factor occupations
have the required moments. The directional size uses the total cell
noise after restoring the reserve loading. -/
theorem varianceClock_smooth_reserved_cell_terminal_jet_envelopes
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 ≤ T)
    (u input noise : E → Ω → C(Icc (0 : ℝ) T,ℝ)) (k : E → C(Icc (0 : ℝ) T,ℝ))
    (q V : Ω → C(Icc (0 : ℝ) T,ℝ)) (g : Ω → ℝ)
    (θ : E → ℝ) (χ : E → ℝ → ℝ) (hχ : ∀ e, χ e =ᶠ[𝓝 (θ e)] id)
    (F J : E → Ω → ℝ → ℝ → ℝ) (hJ : ∀ e w t z, HasDerivAt (F e w t) (J e w t z) z)
    (hq : ∀ w s, 0 ≤ q w s) (hV : ∀ w s, 0 ≤ V w s)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hSign : ∀ x, 0 ≤ deriv a x)
    {U B L K M lo C : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hlo : 0 < lo) (hC : 0 ≤ C)
    (hu : ∀ e w r, |(u e w+θ e • k e) r| ≤ U)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|)
    (hDrv : ∀ x, |a x| ≤ B ∧ |deriv a x| ≤ L ∧
      |deriv (deriv a) x| ≤ K ∧ |deriv (deriv (deriv a)) x| ≤ M) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let endTime : I := ⟨T,hT,le_rfl⟩
    let A := fun w => ∫ r in (0 : ℝ)..T,q w (cl r)
    let V₁ := fun w => ∫ r in (0 : ℝ)..T,V w (cl r)
    let V₂ := fun w => Real.sqrt (∫ r in (0 : ℝ)..T,(V w (cl r))^2)
    let Q₂ := fun w => Real.sqrt (∫ r in (0 : ℝ)..T,(q w (cl r))^2)
    let κ := fun e => Real.sqrt (∫ r in (0 : ℝ)..T,(k e (cl r))^2)
    let Ak := fun e w => ∫ r in (0 : ℝ)..T,(k e (cl r))^2*V w (cl r)
    let load := fun w (v : C(I,ℝ)) (s : I) =>
      (∫ r in (0 : ℝ)..s.val,v (cl r)*q w (cl r))/Real.sqrt (A w)
    let impulse := fun e w => (Real.sqrt (A w))⁻¹ • timePrimitiveContinuousMap hT (q w*k e)
    let d := fun e w => ‖noise e w+g w • impulse e w‖+κ e+Real.sqrt (Ak e w)
    let f := fun e w (z : ℝ × ℝ) => F e w z.1 z.2
    let jac := fun e w (z : ℝ × ℝ) => J e w z.1 z.2
    let dh := fun (H : ℝ × ℝ → ℝ) z => fderiv ℝ H z ((1 : ℝ),0)
    let dg := fun (H : ℝ × ℝ → ℝ) z => fderiv ℝ H z ((0 : ℝ),1)
    let p := fun e w => (θ e,g w)
    let j := fun e w => jac e w (p e w)
    let j₁ := fun e w => dg (jac e w) (p e w)
    let j₂ := fun e w => dg (dg (jac e w)) (p e w)
    let P := fun e w => dh (f e w) (p e w)
    let P₁ := fun e w => dh (jac e w) (p e w)
    let P₂ := fun e w => dh (dg (jac e w)) (p e w)
    let Q := fun e w => dh (dh (f e w)) (p e w)
    let R := fun e w => dh (dh (jac e w)) (p e w)
    (∀ᵐ w ∂μ, 0 < A w) → HasAllFiniteMoments μ A →
    HasAllFiniteMoments μ (fun w => (Real.sqrt (A w))⁻¹) →
    HasAllFiniteMoments μ V₁ → HasAllFiniteMoments μ V₂ → HasAllFiniteMoments μ Q₂ →
    (∀ e, AEStronglyMeasurable (j e) μ ∧ AEStronglyMeasurable (j₁ e) μ ∧
      AEStronglyMeasurable (j₂ e) μ ∧ AEStronglyMeasurable (P e) μ ∧
      AEStronglyMeasurable (P₁ e) μ ∧ AEStronglyMeasurable (P₂ e) μ ∧
      AEStronglyMeasurable (Q e) μ ∧ AEStronglyMeasurable (R e) μ) →
    (∀ e, ∀ᵐ w ∂μ, lo*Real.sqrt (A w)/(1+C*A w) ≤ j e w) →
    (∀ e, ∀ᵐ w ∂μ, ∃ X : ℝ × ℝ → C(I,ℝ), ContDiff ℝ 3 X ∧
      (∀ t z r, X (t,z) r = input e w r+χ e t*noise e w r+z*load w (u e w+χ e t • k e) r-
        ∫ s in (0 : ℝ)..r.val,((u e w+χ e t • k e) (cl s))^2*V w (cl s)*a (X (t,z) (cl s))) ∧
      ∀ t z, F e w t z = X (t,z) endTime) →
    UniformFiniteMomentEnvelope μ 1 (fun e w => (j e w)⁻¹) ∧
    UniformFiniteMomentEnvelope μ 1 j₁ ∧ UniformFiniteMomentEnvelope μ 1 j₂ ∧
    UniformFiniteMomentEnvelope μ d P ∧ UniformFiniteMomentEnvelope μ d P₁ ∧
    UniformFiniteMomentEnvelope μ d P₂ ∧ UniformFiniteMomentEnvelope μ (d*d) Q ∧
    UniformFiniteMomentEnvelope μ (d*d) R := by
  intro I cl endTime A V₁ V₂ Q₂ κ Ak load impulse d f jac dh dg p j j₁ j₂ P P₁ P₂ Q R
    hA hAM hInv hV₁ hV₂ hQ₂ hm hJac hPath
  let base := fun e w => u e w+θ e • k e
  let seed := fun e w => input e w+θ e • noise e w
  let Dh := fun (X : ℝ × ℝ → C(I,ℝ)) z => fderiv ℝ X z ((1 : ℝ),0)
  let Dg := fun (X : ℝ × ℝ → C(I,ℝ)) z => fderiv ℝ X z ((0 : ℝ),1)
  have hRef (e : E) : ∀ᵐ w ∂μ, ∃ X : ℝ × ℝ → C(I,ℝ), ContDiff ℝ 3 X ∧
      (∀ t z r, X (t,z) r = seed e w r+t*noise e w r+z*load w (base e w+t • k e) r-
        ∫ s in (0 : ℝ)..r.val,((base e w+t • k e) (cl s))^2*V w (cl s)*a (X (t,z) (cl s))) ∧
      let p₀ := ((0 : ℝ),g w)
      P e w = Dh X p₀ endTime ∧ P₁ e w = Dh (Dg X) p₀ endTime ∧
      P₂ e w = Dg (Dg (Dh X)) p₀ endTime ∧ Q e w = Dh (Dh X) p₀ endTime ∧
      R e w = Dh (Dh (Dg X)) p₀ endTime ∧
      j₁ e w = Dg (Dg X) p₀ endTime ∧ j₂ e w = Dg (Dg (Dg X)) p₀ endTime := by
    filter_upwards [hPath e] with w hw
    obtain ⟨X,hXC,hXE,hF⟩ := hw
    obtain ⟨Y,hYC,hYE,hJets⟩ := exists_affine_reference_for_terminal_score_jets
      hT (u e w) (k e) (q w) (V w) (input e w) (noise e w) X (F e w) (J e w) (χ e) (θ e)
      (hχ e) (hV w) hXC ha hSign hL hB hLip (fun x => (hDrv x).1) hXE hF (hJ e w)
    obtain ⟨hP,_,hP₁,hP₂,hj₁,hj₂,hQ,hR⟩ := hJets (g w)
    exact ⟨Y,hYC,hYE,hP,hP₁,hP₂,hQ,hR,hj₁,hj₂⟩
  have hsqrt := hAM.sqrt_of_nonneg (hA.mono (fun _ h => h.le))
  obtain ⟨hP,hP₁,hP₂,hQ,hR⟩ := varianceClock_affine_reference_uniform_height_jet_envelopes
    μ hT base seed noise k q V g hq hV ha hSign hU hB hL hK hM hu hDrv P P₁ Q R P₂ (fun e => by
      obtain ⟨_,_,_,hP,hP₁,hP₂,hQ,hR⟩ := hm e
      exact ⟨hP,hP₁,hQ,hR,hP₂⟩) hA hsqrt hInv hV₁ hV₂ hQ₂ (fun e => by
      filter_upwards [hRef e] with w hw
      obtain ⟨X,hXC,hXE,hP,hP₁,hP₂,hQ,hR,_,_⟩ := hw
      exact ⟨X,hXC,hXE,hP,hP₁,hQ,hR,hP₂⟩)
  obtain ⟨hinv,hj₁,hj₂⟩ := varianceClock_reserved_uniform_spatial_jet_envelopes μ A V₁ j j₁ j₂
    hAM hA hsqrt hInv hV₁ (U := U) (L₂ := K) (L₃ := M) hlo hC
    (fun e => (hm e).1) (fun e => (hm e).2.1) (fun e => (hm e).2.2.1) (fun e => by
      filter_upwards [hA,hJac e,hRef e] with w hAw hLower hY
      obtain ⟨Y,hYC,hYE,_,_,_,_,_,hj₁,hj₂⟩ := hY
      have hh := varianceClock_reference_reserve_partial_budgets hT (base e w) (q w) (V w) (seed e w) Y
        ha hYC hSign (hV w) (hq w) hU hK hM (hu e w) (fun x => (hDrv x).2.2.1)
        (fun x => (hDrv x).2.2.2) hAw (fun z r => by
          simpa only [zero_mul,add_zero,zero_smul] using hYE 0 z r) (g w) endTime
      exact ⟨hLower,hj₁ ▸ hh.2.1,hj₂ ▸ hh.2.2⟩)
  exact ⟨hinv,hj₁,hj₂,hP,hP₁,hP₂,hQ,hR⟩

end DufetelleMath.MathematicalFinance
