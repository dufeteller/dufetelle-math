/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedHardy
import Foundations.MeasureTheory.BoundedRealLpMultiplier

/-! Multiplication by a smooth bounded price score on the physical CIR graph. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

private noncomputable def cirRealJetInsertion (i : Fin 3) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i (1 : ℝ))

private noncomputable def cirCombineLpJet (μ : Measure (ℝ × ℝ)) (F G H : Lp ℝ 2 μ) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 μ :=
  (cirRealJetInsertion 0).compLpL 2 μ F+(cirRealJetInsertion 1).compLpL 2 μ G+
    (cirRealJetInsertion 2).compLpL 2 μ H

private theorem cirCombineLpJet_ae (μ : Measure (ℝ × ℝ)) (F G H : Lp ℝ 2 μ) :
    cirCombineLpJet μ F G H =ᵐ[μ] fun z => WithLp.toLp 2 ![F z,G z,H z] := by
  let X := (cirRealJetInsertion 0).compLpL 2 μ F
  let Y := (cirRealJetInsertion 1).compLpL 2 μ G
  let Z := (cirRealJetInsertion 2).compLpL 2 μ H
  filter_upwards [Lp.coeFn_add (X+Y) Z,Lp.coeFn_add X Y,
    (cirRealJetInsertion 0).coeFn_compLpL F,(cirRealJetInsertion 1).coeFn_compLpL G,
    (cirRealJetInsertion 2).coeFn_compLpL H] with z h₀ h₁ hx hy hz
  change (X+Y+Z) z = _
  change X z = _ at hx
  change Y z = _ at hy
  change Z z = _ at hz
  rw [h₀,Pi.add_apply,h₁,Pi.add_apply,hx,hy,hz]
  ext i
  have e (a b c : ℝ) (i : Fin 3) :
      (cirRealJetInsertion 0 a+cirRealJetInsertion 1 b+cirRealJetInsertion 2 c).ofLp i =
        a*(Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) i+b*(Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) i+
          c*(Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) i := rfl
  rw [e]
  fin_cases i <;> simp

private noncomputable def cirInteriorTest_mulPrice (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (v : cirInteriorTests) : cirInteriorTests := by
  let f (z : ℝ × ℝ) := b z.1*v.val z
  have hC : ContDiff ℝ ∞ v.val := v.prop.1
  have hK : HasCompactSupport v.val := v.prop.2.1
  exact ⟨f,(hb.comp contDiff_fst).mul hC,hK.mul_left,tsupport_mul_subset_right.trans v.prop.2.2⟩

private theorem cirInteriorTest_mulPrice_derivatives (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (v : cirInteriorTests) (z : ℝ × ℝ) :
    let u := (cirInteriorTest_mulPrice b hb v).val
    fderiv ℝ u z (1,0) = b z.1*fderiv ℝ v.val z (1,0)+deriv b z.1*v.val z ∧
      fderiv ℝ u z (0,1) = b z.1*fderiv ℝ v.val z (0,1) := by
  intro u
  have hv : ContDiff ℝ ∞ v.val := v.prop.1
  have h₁ := (hb.differentiable (by simp) z.1).hasDerivAt.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h₂ := (hv.differentiable (by simp) z).hasFDerivAt
  have hd := (h₁.fun_mul h₂).fderiv
  change fderiv ℝ u z = _ at hd
  rw [hd]
  constructor <;> simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',Function.comp_apply,smul_eq_mul,map_zero,mul_zero,add_zero,deriv,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul]
  rw [mul_comm (v.val z)]

private noncomputable def cirPriceMultipliedJet {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B D : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) (hD : ∀ x, ‖deriv b x‖ ≤ D) :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 3)) 2 (cirEnergyMeasure ν rate j heavy) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let X := cirClosedEnergyGraph_component ν rate μ 1
  let Y := cirClosedEnergyGraph_component ν rate μ 2
  let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false
  let b₀ (z : ℝ × ℝ) := b z.1
  let b₁ (z : ℝ × ℝ) := deriv b z.1
  let P := boundedRealLpMultiplier (p := 2) (μ := μ) (b := b₀)
    (hb.continuous.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun z => hB z.1)
  let Q := boundedRealLpMultiplier (p := 2) (μ := μ) (b := b₁)
    (((hb.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_deriv_one).comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun z => hD z.1)
  exact ((cirRealJetInsertion 0).compLpL 2 μ).comp (P.comp S) +
    ((cirRealJetInsertion 1).compLpL 2 μ).comp (P.comp X+Real.sqrt (rate/ν) • Q.comp H)+
    ((cirRealJetInsertion 2).compLpL 2 μ).comp (P.comp Y)

private theorem cirPriceMultipliedJet_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B D : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) (hD : ∀ x, ‖deriv b x‖ ≤ D)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let X := cirClosedEnergyGraph_component ν rate μ 1
    let Y := cirClosedEnergyGraph_component ν rate μ 2
    cirPriceMultipliedJet hν hr j heavy b hb hB hD u =ᵐ[μ] fun z => WithLp.toLp 2
      ![b z.1*S u z, b z.1*X u z+deriv b z.1*Real.sqrt (rate*z.2/ν)*S u z,b z.1*Y u z] := by
  intro μ S X Y
  let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false
  let b₀ (z : ℝ × ℝ) := b z.1
  let b₁ (z : ℝ × ℝ) := deriv b z.1
  let hP := (hb.continuous.comp continuous_fst).aestronglyMeasurable (μ := μ)
  let hQ := (((hb.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_deriv_one).comp continuous_fst).aestronglyMeasurable (μ := μ)
  let P := boundedRealLpMultiplier (p := 2) (b := b₀) hP (ae_of_all _ fun z => hB z.1)
  let Q := boundedRealLpMultiplier (p := 2) (b := b₁) hQ (ae_of_all _ fun z => hD z.1)
  let k := Real.sqrt (rate/ν)
  let F := P (S u)
  let G := P (X u)+k • Q (H u)
  let R := P (Y u)
  change cirCombineLpJet μ F G R =ᵐ[μ] _
  refine (cirCombineLpJet_ae μ F G R).trans ?_
  filter_upwards [boundedRealLpMultiplier_ae hP (ae_of_all _ fun z => hB z.1) (S u),
    boundedRealLpMultiplier_ae hP (ae_of_all _ fun z => hB z.1) (X u),
    boundedRealLpMultiplier_ae hP (ae_of_all _ fun z => hB z.1) (Y u),
    boundedRealLpMultiplier_ae hQ (ae_of_all _ fun z => hD z.1) (H u),
    Lp.coeFn_add (P (X u)) (k • Q (H u)), Lp.coeFn_smul k (Q (H u)),
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false u] with z hS hX hY hD' hG hSm hH
  change F z = b z.1*S u z at hS
  change P (X u) z = b z.1*X u z at hX
  change R z = b z.1*Y u z at hY
  change Q (H u) z = deriv b z.1*H u z at hD'
  change G z = _ at hG
  change H u z = Real.sqrt z.2*S u z at hH
  rw [hS,hG,Pi.add_apply,hX,hSm,Pi.smul_apply,hD',hH,hY]
  congr 2
  rw [show rate*z.2/ν = (rate/ν)*z.2 by ring,Real.sqrt_mul (by positivity)]
  dsimp [k]
  ring_nf

/-- Multiplication by a bounded smooth price profile with bounded first
derivative preserves the closed CIR energy graph. -/
noncomputable def cirClosedEnergyGraph_mulPrice {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B D : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) (hD : ∀ x, ‖deriv b x‖ ≤ D) :
    cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let E := EuclideanSpace ℝ (Fin 3)
  let P := cirPriceMultipliedJet hν hr j heavy b hb hB hD
  refine P.codRestrict _ fun u => ?_
  have hClosed : IsClosed (cirClosedEnergyGraph ν rate μ : Set (Lp E 2 μ)) :=
    (cirInteriorTestJetLinearMap ν rate μ).range.isClosed_topologicalClosure
  refine (denseRange_cirInteriorTestOnGraph ν rate μ).induction_on u (hClosed.preimage P.continuous) ?_
  intro v
  let X := cirInteriorTestOnGraph ν rate μ v
  let V := cirInteriorTest_mulPrice b hb v
  let J := cirInteriorTestJetLinearMap ν rate μ V
  have hE : P X = J := by
    apply Lp.ext
    filter_upwards [cirPriceMultipliedJet_ae hν hr j heavy b hb hB hD X,
      (memLp_cirEnergyJet ν rate μ V).coeFn_toLp,
      cirClosedEnergyGraph_component_on_test ν rate μ 0 v,
      cirClosedEnergyGraph_component_on_test ν rate μ 1 v,
      cirClosedEnergyGraph_component_on_test ν rate μ 2 v] with z hp hj h₀ h₁ h₂
    change P X z = _ at hp
    change J z = _ at hj
    change cirClosedEnergyGraph_component ν rate μ 0 X z = v.val z at h₀
    change cirClosedEnergyGraph_component ν rate μ 1 X z = Real.sqrt (rate*z.2/ν)*fderiv ℝ v.val z (1,0) at h₁
    change cirClosedEnergyGraph_component ν rate μ 2 X z = Real.sqrt z.2*fderiv ℝ v.val z (0,1) at h₂
    rw [hp,hj,h₀,h₁,h₂]
    obtain ⟨hX,hY⟩ := cirInteriorTest_mulPrice_derivatives b hb v z
    change WithLp.toLp 2 ![b z.1*v.val z,_,_] = WithLp.toLp 2
      ![b z.1*v.val z,Real.sqrt (rate*z.2/ν)*fderiv ℝ V.val z (1,0),Real.sqrt z.2*fderiv ℝ V.val z (0,1)]
    change fderiv ℝ V.val z (1,0) = _ at hX
    change fderiv ℝ V.val z (0,1) = _ at hY
    rw [hX,hY]
    ext i
    fin_cases i <;> simp <;> ring
  change P X ∈ cirClosedEnergyGraph ν rate μ
  rw [hE]
  exact (cirInteriorTestOnGraph ν rate μ V).prop

/-- Multiplication has the physical product rule on all three components
of the closed graph. -/
theorem cirClosedEnergyGraph_mulPrice_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B D : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) (hD : ∀ x, ‖deriv b x‖ ≤ D)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let X := cirClosedEnergyGraph_component ν rate μ 1
    let Y := cirClosedEnergyGraph_component ν rate μ 2
    (cirClosedEnergyGraph_mulPrice hν hr j heavy b hb hB hD u).val =ᵐ[μ] fun z => WithLp.toLp 2
      ![b z.1*S u z,b z.1*X u z+deriv b z.1*Real.sqrt (rate*z.2/ν)*S u z,b z.1*Y u z] :=
  cirPriceMultipliedJet_ae hν hr j heavy b hb hB hD u

/-- The three scalar projections of the multiplied graph jet satisfy the
price product rule. -/
theorem cirClosedEnergyGraph_mulPrice_component_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B D : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) (hD : ∀ x, ‖deriv b x‖ ≤ D)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) (i : Fin 3) :
    let μ := cirEnergyMeasure ν rate j heavy
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let X := cirClosedEnergyGraph_component ν rate μ 1
    let Y := cirClosedEnergyGraph_component ν rate μ 2
    cirClosedEnergyGraph_component ν rate μ i (cirClosedEnergyGraph_mulPrice hν hr j heavy b hb hB hD u) =ᵐ[μ]
      fun z => (![b z.1*S u z,b z.1*X u z+deriv b z.1*Real.sqrt (rate*z.2/ν)*S u z,b z.1*Y u z] : Fin 3 → ℝ) i := by
  intro μ S X Y
  let v := cirClosedEnergyGraph_mulPrice hν hr j heavy b hb hB hD u
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  change P.compLpL 2 μ v.val =ᵐ[μ] _
  filter_upwards [P.coeFn_compLpL v.val,cirClosedEnergyGraph_mulPrice_ae hν hr j heavy b hb hB hD u]
    with z hp hv
  change v.val z = _ at hv
  rw [hp,hv]
  rfl

/-- The multiplier norm is controlled by the two uniform price bounds
and the vertical Hardy constant. -/
theorem cirClosedEnergyGraph_mulPrice_norm_le {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) {B D : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) (hD : ∀ x, ‖deriv b x‖ ≤ D)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    ‖cirClosedEnergyGraph_mulPrice hν hr j heavy b hb hB hD u‖ ≤
      (3*B+Real.sqrt (rate/ν)*Real.sqrt (2*(if heavy then ν+1 else ν)/rate+4/rate^2)*D)*‖u‖ := by
  let μ := cirEnergyMeasure ν rate j heavy
  let E := EuclideanSpace ℝ (Fin 3)
  let k := Real.sqrt (rate/ν)
  let C := Real.sqrt (2*(if heavy then ν+1 else ν)/rate+4/rate^2)
  let A (i : Fin 3) := (cirRealJetInsertion i).compLpL 2 μ
  let P₀ (i : Fin 3) := cirClosedEnergyGraph_component ν rate μ i
  let H := cirClosedEnergyGraph_hardyMul hν hr j heavy false
  let b₀ (z : ℝ × ℝ) := b z.1
  let b₁ (z : ℝ × ℝ) := deriv b z.1
  have h₀ : AEStronglyMeasurable b₀ μ := (hb.continuous.comp continuous_fst).aestronglyMeasurable
  have h₁ : AEStronglyMeasurable b₁ μ :=
    (((hb.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuous_deriv_one).comp
      continuous_fst).aestronglyMeasurable
  let P := boundedRealLpMultiplier (p := 2) h₀ (ae_of_all _ fun z => hB z.1)
  let Q := boundedRealLpMultiplier (p := 2) h₁ (ae_of_all _ fun z => hD z.1)
  have hB₀ := (norm_nonneg _).trans (hB 0)
  have hD₀ := (norm_nonneg _).trans (hD 0)
  have hP : ‖P‖ ≤ B := norm_boundedRealLpMultiplier_le h₀ hB₀ _
  have hQ : ‖Q‖ ≤ D := norm_boundedRealLpMultiplier_le h₁ hD₀ _
  have hA (i : Fin 3) (f : Lp ℝ 2 μ) : ‖A i f‖ ≤ ‖f‖ := by
    have hI : ‖cirRealJetInsertion i‖ ≤ 1 := (cirRealJetInsertion i).opNorm_le_bound zero_le_one fun a => by
      change ‖a • (PiLp.single 2 i (1 : ℝ) : E)‖ ≤ 1*‖a‖
      rw [norm_smul,PiLp.norm_single,norm_one,mul_one,one_mul]
    have hAn : ‖A i‖ ≤ 1 := ((cirRealJetInsertion i).norm_compLpL_le (p := 2) (μ := μ)).trans hI
    simpa only [one_mul] using ((A i).le_opNorm f).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg f))
  have hS (i : Fin 3) : ‖P₀ i u‖ ≤ ‖u‖ := by
    let K := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
    have hK : ‖K‖ ≤ 1 := K.opNorm_le_bound zero_le_one fun ξ => by
      rw [one_mul]
      exact PiLp.norm_apply_le ξ i
    change ‖K.compLpL 2 μ u.val‖ ≤ ‖u.val‖
    have hk' := (K.norm_compLpL_le (p := 2) (μ := μ)).trans hK
    simpa only [one_mul] using ((K.compLpL 2 μ).le_opNorm u.val).trans
      (mul_le_mul_of_nonneg_right hk' (norm_nonneg u.val))
  have hHn : ‖H‖ ≤ C := by
    dsimp only [H]
    unfold cirClosedEnergyGraph_hardyMul
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have hH : ‖H u‖ ≤ C*‖u‖ :=
    (H.le_opNorm _).trans (mul_le_mul_of_nonneg_right hHn (norm_nonneg _))
  have hu (i : Fin 3) : ‖P (P₀ i u)‖ ≤ B*‖u‖ :=
    (P.le_opNorm _).trans (mul_le_mul hP (hS i) (norm_nonneg _) hB₀)
  have hv : ‖k • Q (H u)‖ ≤ k*(D*(C*‖u‖)) := by
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((Q.le_opNorm _).trans (mul_le_mul hQ hH (norm_nonneg _) hD₀))
      (Real.sqrt_nonneg _)
  change ‖A 0 (P (P₀ 0 u))+A 1 (P (P₀ 1 u)+k • Q (H u))+A 2 (P (P₀ 2 u))‖ ≤ (3*B+k*C*D)*‖u‖
  calc
    _ ≤ B*‖u‖+(B*‖u‖+k*(D*(C*‖u‖)))+B*‖u‖ := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact (hA 0 _).trans (hu 0)
      · exact (hA 1 _).trans ((norm_add_le _ _).trans (add_le_add (hu 1) hv))
      · exact (hA 2 _).trans (hu 2)
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
