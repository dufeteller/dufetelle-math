/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockHigherHeightJets
import DufetelleMath.MathematicalFinance.VarianceClockReservedSpatialJets

/-! Complete directional bounds for the actual affine Lamperti cell variations. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace DufetelleMath.MathematicalFinance

/-- Complete directional budgets on an affine variance-clock cell.
The source size is the supremum of the actual additive shock plus
its calendar norm and the square root of its quadratic occupation. -/
private theorem varianceClock_affine_height_cell_directional_budgets
    {T : ℝ} (hT : 0 ≤ T) (u k q V input noise : C(Icc (0 : ℝ) T,ℝ))
    (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ)) {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hX : ContDiff ℝ 3 X)
    (hSign : ∀ x, 0 ≤ deriv a x) (hV : ∀ s, 0 ≤ V s) (hq : ∀ s, 0 ≤ q s)
    {U B L K M : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hu : ∀ s, |u s| ≤ U)
    (hA : ∀ x, |a x| ≤ B ∧ |deriv a x| ≤ L ∧
      |deriv (deriv a) x| ≤ K ∧ |deriv (deriv (deriv a)) x| ≤ M) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    let loading := fun (v : C(I,ℝ)) (t : I) =>
      (∫ r in (0 : ℝ)..t.val,v (cl r)*q (cl r))/Real.sqrt A
    0 < A →
    (∀ θ g t, X (θ,g) t = input t+θ*noise t+g*loading (u+θ • k) t-
      ∫ r in (0 : ℝ)..t.val,((u+θ • k) (cl r))^2*V (cl r)*a (X (θ,g) (cl r))) →
    let κ := Real.sqrt (∫ r in (0 : ℝ)..T,(k (cl r))^2)
    let V₂ := Real.sqrt (∫ r in (0 : ℝ)..T,(V (cl r))^2)
    let Q₂ := Real.sqrt (∫ r in (0 : ℝ)..T,(q (cl r))^2)
    let V₁ := ∫ r in (0 : ℝ)..T,V (cl r)
    let Ak := ∫ r in (0 : ℝ)..T,(k (cl r))^2*V (cl r)
    let W := U^2*V₁
    let D₁ := 2*U*V₂
    let G₀ := U*Real.sqrt A
    let H₀ := K*G₀^2*W
    let Cp := 2+4*U*B*V₂
    let Cy := (Real.sqrt A)⁻¹*Q₂+2*U*L*G₀*V₂+U^2*K*Cp*G₀*V₁
    let Cq := K*Cp^2*W+2*L*Cp*D₁+2*B
    let Cr := (2*K*Cp*Cy+(M*Cp^2+K*Cq)*G₀)*W+(2*L*Cy+2*K*Cp*G₀)*D₁+2*L*G₀
    let Cs := (2*K*G₀*Cy+(M*G₀^2+K*H₀)*Cp)*W+(K*G₀^2+L*H₀)*D₁
    let impulse : C(I,ℝ) := (Real.sqrt A)⁻¹ • timePrimitiveContinuousMap hT (q*k)
    ∀ g (t : I),
      let size := ‖noise+g • impulse‖+κ+Real.sqrt Ak
      let X₁ := fun θ => X (θ,g)
      let P := fun z => fderiv ℝ X (0,z) ((1 : ℝ),0)
      let G := fun θ => fderiv ℝ X (θ,g) ((0 : ℝ),1)
      |deriv X₁ 0 t| ≤ Cp*size ∧ |deriv G 0 t| ≤ Cy*size ∧
      |deriv (deriv X₁) 0 t| ≤ Cq*size^2 ∧
      |deriv (deriv G) 0 t| ≤ Cr*size^2 ∧ |deriv (deriv P) g t| ≤ Cs*size := by
  intro I cl A loading hApos hEq κ V₂ Q₂ V₁ Ak W D₁ G₀ H₀ Cp Cy Cq Cr Cs impulse g t size X₁ P G
  let E := C(I,ℝ)
  let X₂ := fun z => X (0,z)
  let J := noise+g • impulse
  let Q := deriv (deriv X₁) 0
  let R := deriv (deriv G) 0
  let S := deriv (deriv P) g
  let extend := fun (p : E) s => p (cl s)
  have hc (f : E) : Continuous (extend f) := f.continuous.comp continuous_projIcc
  have ha₁ : ContDiff ℝ 2 (deriv a) := (show ContDiff ℝ (2+1) a from ha).deriv'
  have ha₂ : ContDiff ℝ 1 (deriv (deriv a)) := (show ContDiff ℝ (1+1) (deriv a) from ha₁).deriv'
  have hDa (x : ℝ) : HasDerivAt a (deriv a x) x := ((ha.differentiable (by norm_num)) x).hasDerivAt
  have hDa₁ (x : ℝ) : HasDerivAt (deriv a) (deriv (deriv a) x) x :=
    ((ha₁.differentiable (by norm_num)) x).hasDerivAt
  have hDa₂ (x : ℝ) : HasDerivAt (deriv (deriv a)) (deriv (deriv (deriv a)) x) x :=
    ((ha₂.differentiable (by norm_num)) x).hasDerivAt
  have hX₂ : ContDiff ℝ 3 X₂ := hX.comp (contDiff_const.prodMk contDiff_id)
  have hPureEq (z : ℝ) (s : I) : X₂ z s = input s+z*loading u s-
      ∫ r in (0 : ℝ)..s.val,(u (cl r))^2*V (cl r)*a (X₂ z (cl r)) := by
    simpa only [X₂,zero_smul,add_zero,zero_mul] using hEq 0 z s
  have hPure (s : I) : |deriv X₂ g s| ≤ G₀ ∧ |deriv (deriv X₂) g s| ≤ H₀ := by
    have h := varianceClock_reserved_spatial_jet_budget hT u q V input X₂ ha.continuous ha₁.continuous
      ha₂.continuous (ha₂.continuous_deriv le_rfl) hDa hDa₁ hDa₂ hX₂ hSign hV hq hU hK hM
      hu (fun z => (hA z).2.2.1) (fun z => (hA z).2.2.2) hApos hPureEq g s
    refine ⟨h.1,h.2.1.trans_eq ?_⟩
    dsimp only [H₀,W]
    ring
  have hG' : G 0 = deriv X₂ g := by
    have hEmbed : HasDerivAt (fun z : ℝ => ((0 : ℝ),z)) ((0 : ℝ),1) g :=
      (hasDerivAt_const g (0 : ℝ)).prodMk (hasDerivAt_id g)
    exact ((hX.differentiable (by norm_num) (0,g)).hasFDerivAt.comp_hasDerivAt g hEmbed).deriv.symm
  have hImpulse (s : I) : impulse s = loading k s := by
    change (Real.sqrt A)⁻¹*(∫ r in (0 : ℝ)..s.val,q (cl r)*k (cl r)) = _
    rw [show (∫ r in (0 : ℝ)..s.val,q (cl r)*k (cl r)) =
      ∫ r in (0 : ℝ)..s.val,k (cl r)*q (cl r) from intervalIntegral.integral_congr (fun r _ => mul_comm _ _)]
    dsimp only [loading]
    rw [div_eq_mul_inv,mul_comm]
  let N := ‖J‖
  let Cinv := (Real.sqrt A)⁻¹
  let Pstart := 2*(N+2*U*B*(κ*V₂))
  have hV₁ : 0 ≤ V₁ := intervalIntegral.integral_nonneg_of_forall hT (fun r => hV (cl r))
  have hAk : 0 ≤ Ak := intervalIntegral.integral_nonneg_of_forall hT (fun r => mul_nonneg (sq_nonneg _) (hV (cl r)))
  have hN : 0 ≤ N := norm_nonneg _
  have hCinv : 0 ≤ Cinv := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hG₀ : 0 ≤ G₀ := mul_nonneg hU (Real.sqrt_nonneg _)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀,W]; positivity
  have hPstart : 0 ≤ Pstart := by dsimp only [Pstart,κ,V₂]; positivity
  have hJet := varianceClock_affine_height_jet_equations hT u k q V input noise X
    ha.continuous ha₁.continuous ha₂.continuous hDa hDa₁ (hX.of_le (by norm_num)) hEq g
  have htVal (s : ℝ) (hs : s ∈ Icc 0 T) : (cl s).val = s := congrArg Subtype.val (projIcc_of_mem hT hs)
  have hPEq (s : ℝ) (hs : s ∈ Icc 0 T) : extend (deriv X₁ 0) s = extend J s-
      ∫ r in (0 : ℝ)..s,(extend u r)^2*extend V r*deriv a (extend (X (0,g)) r)*extend (deriv X₁ 0) r+
      2*extend u r*extend k r*extend V r*a (extend (X (0,g)) r) := by
    have hh := (hJet (cl s)).1
    rw [htVal s hs] at hh
    change extend (deriv X₁ 0) s = noise (cl s)+g*loading k (cl s)-
      ∫ r in (0 : ℝ)..s,(extend u r)^2*extend V r*deriv a (extend (X (0,g)) r)*extend (deriv X₁ 0) r+
      2*extend u r*extend k r*extend V r*a (extend (X (0,g)) r) at hh
    rw [← hImpulse] at hh
    exact hh
  have hPbound := abs_varianceClock_height_response_le (hc u) (hc k) (hc V) ha.continuous ha₁.continuous
    (hc (X (0,g))) (hc J) (hc (deriv X₁ 0)) hSign (fun s => hV (cl s)) hU hB (fun s _ => hu (cl s))
    (fun x => (hA x).1) (fun s _ => J.norm_coe_le_norm (cl s)) hPEq
  have hYEq (s : ℝ) (hs : s ∈ Icc 0 T) : extend (deriv G 0) s =
      (∫ r in (0 : ℝ)..s,Cinv*extend k r*extend q r-extend V r*
        (2*extend u r*extend k r*deriv a (extend (X (0,g)) r)*extend (G 0) r+
          (extend u r)^2*deriv (deriv a) (extend (X (0,g)) r)*extend (deriv X₁ 0) r*extend (G 0) r))-
      ∫ r in (0 : ℝ)..s,(extend u r)^2*extend V r*deriv a (extend (X (0,g)) r)*extend (deriv G 0) r := by
    have hh := (hJet (cl s)).2
    rw [htVal s hs] at hh
    let f₁ := fun r => Cinv*extend k r*extend q r
    let f₂ := fun r => extend V r*(2*extend u r*extend k r*deriv a (extend (X (0,g)) r)*extend (G 0) r+
      (extend u r)^2*deriv (deriv a) (extend (X (0,g)) r)*extend (deriv X₁ 0) r*extend (G 0) r)
    let f₃ := fun r => (extend u r)^2*extend V r*deriv a (extend (X (0,g)) r)*extend (deriv G 0) r
    have hf₁ : Continuous f₁ := (continuous_const.mul (hc k)).mul (hc q)
    have hf₂ : Continuous f₂ := (hc V).mul
      (((((continuous_const.mul (hc u)).mul (hc k)).mul (ha₁.continuous.comp (hc _))).mul (hc _)).add
        (((((hc u).pow 2).mul (ha₂.continuous.comp (hc _))).mul (hc _)).mul (hc _)))
    have hf₃ : Continuous f₃ := ((((hc u).pow 2).mul (hc V)).mul (ha₁.continuous.comp (hc _))).mul (hc _)
    have he : loading k (cl s) = ∫ r in (0 : ℝ)..s,f₁ r := by
      dsimp only [loading]
      rw [htVal s hs]
      have h : (fun r => f₁ r) = fun r => Cinv*(extend k r*extend q r) := funext (fun r => by
        dsimp only [f₁]; ring)
      rw [h,intervalIntegral.integral_const_mul,div_eq_mul_inv]
      exact mul_comm _ _
    change extend (deriv G 0) s = (∫ r in (0 : ℝ)..s,f₁ r-f₂ r)-∫ r in (0 : ℝ)..s,f₃ r
    change extend (deriv G 0) s = loading k (cl s)-∫ r in (0 : ℝ)..s,f₃ r+f₂ r at hh
    rw [he,intervalIntegral.integral_add (f := f₃) (g := f₂) (hf₃.intervalIntegrable _ _) (hf₂.intervalIntegrable _ _)] at hh
    rw [intervalIntegral.integral_sub (f := f₁) (g := f₂) (hf₁.intervalIntegrable _ _) (hf₂.intervalIntegrable _ _)]
    linarith only [hh]
  have hYbound := abs_varianceClock_reserved_height_mixed_response_le (hc u) (hc k) (hc q) (hc V)
    ha₁.continuous ha₂.continuous (hc (X (0,g))) (hc (deriv X₁ 0)) (hc (G 0)) (hc (deriv G 0))
    hSign (fun r => hV (cl r)) hU hL hK hCinv hPstart hG₀ (fun r _ => hu (cl r))
    (fun x => (hA x).2.1) (fun x => (hA x).2.2.1) hPbound
    (fun r _ => by rw [hG']; exact (hPure (cl r)).1) hYEq
  have hFirst := abs_varianceClock_height_jet_le_of_directional_budget hT hU hB hL hK hCinv hG₀ hN
    (extend k) (extend q) (extend V) (extend (deriv X₁ 0)) (extend (deriv G 0))
    (fun r => hV (cl r)) hPbound hYbound
  have hFirst' (s : I) : |deriv X₁ 0 s| ≤ Cp*size ∧ |deriv G 0 s| ≤ Cy*size := by
    have hh := hFirst s.val s.2
    have hCl : cl s.val = s := projIcc_val hT s
    have hh₁ : |deriv X₁ 0 s| ≤ Cp*(N+κ) := by simpa only [extend,hCl] using hh.1
    have hh₂ : |deriv G 0 s| ≤ Cy*(N+κ) := by simpa only [extend,hCl] using hh.2
    have hsize : N+κ ≤ size := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact ⟨hh₁.trans (mul_le_mul_of_nonneg_left hsize (by dsimp only [Cp,V₂]; positivity)),
      hh₂.trans (mul_le_mul_of_nonneg_left hsize (by dsimp only [Cy,Cp,V₂,Q₂]; positivity))⟩
  have hsize₀ : 0 ≤ size := by dsimp only [size,κ]; positivity
  have hCp : 0 ≤ Cp := by dsimp only [Cp,V₂]; positivity
  have hCy : 0 ≤ Cy := by dsimp only [Cy,Cp,V₂,Q₂]; positivity
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg _) hV₁
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁,V₂]; positivity
  have hW₁ : D₁*κ ≤ D₁*size := mul_le_mul_of_nonneg_left
    (show κ ≤ size from (le_add_of_nonneg_left hN).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) hD₁
  have hW₂ : 2*Ak ≤ 2*size^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg Ak) (show Real.sqrt Ak ≤ size from
      le_add_of_nonneg_left (add_nonneg hN (Real.sqrt_nonneg _))) 2
    rw [Real.sq_sqrt hAk] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  let Q₀ := K*(Cp*size)^2*W+2*L*(Cp*size)*(D₁*κ)+B*(2*Ak)
  have hHigh := varianceClock_affine_higher_height_jet_budgets hT u k q V input noise X ha hX hSign hV
    hU hB hL hK hM hu hA hEq g (mul_nonneg hCp hsize₀) (mul_nonneg hCy hsize₀) hG₀ hH₀
    (fun s => ⟨(hFirst' s).1,(hFirst' s).2,(hPure s).1,(hPure s).2⟩) t
  have hBound := varianceClock_higher_jet_directional_envelopes hB hL hK hM hCp hCy hG₀ hH₀ hW
    hsize₀ (mul_nonneg hCp hsize₀) (mul_nonneg hCy hsize₀) (mul_nonneg hD₁ (Real.sqrt_nonneg _))
    (le_refl (Cp*size)) (le_refl (Cy*size)) hW₁ hW₂ (le_refl Q₀) hHigh.2.1 hHigh.2.2
  have hQbudget : |Q t| ≤ Q₀ := hHigh.1
  have hQd : Q₀ ≤ Cq*size^2 := by
    convert hBound.1 using 1
    dsimp only [Cq]
    ring
  have hRd : |R t| ≤ Cr*size^2 := by
    convert hBound.2.1 using 1
    dsimp only [Cr,Cq]
    ring
  exact ⟨(hFirst' t).1,(hFirst' t).2,hQbudget.trans hQd,hRd,hBound.2.2⟩

/-- Complete directional budgets on an affine variance-clock cell.
The source size is the supremum of the actual additive shock plus
its calendar norm and the square root of its quadratic occupation. -/
theorem varianceClock_affine_height_cell_partial_budgets
    {T : ℝ} (hT : 0 ≤ T) (u k q V input noise : C(Icc (0 : ℝ) T,ℝ))
    (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ)) {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hX : ContDiff ℝ 3 X)
    (hSign : ∀ x, 0 ≤ deriv a x) (hV : ∀ s, 0 ≤ V s) (hq : ∀ s, 0 ≤ q s)
    {U B L K M : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hu : ∀ s, |u s| ≤ U)
    (hA : ∀ x, |a x| ≤ B ∧ |deriv a x| ≤ L ∧
      |deriv (deriv a) x| ≤ K ∧ |deriv (deriv (deriv a)) x| ≤ M) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    let loading := fun (v : C(I,ℝ)) (t : I) =>
      (∫ r in (0 : ℝ)..t.val,v (cl r)*q (cl r))/Real.sqrt A
    0 < A →
    (∀ θ g t, X (θ,g) t = input t+θ*noise t+g*loading (u+θ • k) t-
      ∫ r in (0 : ℝ)..t.val,((u+θ • k) (cl r))^2*V (cl r)*a (X (θ,g) (cl r))) →
    let κ := Real.sqrt (∫ r in (0 : ℝ)..T,(k (cl r))^2)
    let V₂ := Real.sqrt (∫ r in (0 : ℝ)..T,(V (cl r))^2)
    let Q₂ := Real.sqrt (∫ r in (0 : ℝ)..T,(q (cl r))^2)
    let V₁ := ∫ r in (0 : ℝ)..T,V (cl r)
    let Ak := ∫ r in (0 : ℝ)..T,(k (cl r))^2*V (cl r)
    let W := U^2*V₁
    let D₁ := 2*U*V₂
    let G₀ := U*Real.sqrt A
    let H₀ := K*G₀^2*W
    let Cp := 2+4*U*B*V₂
    let Cy := (Real.sqrt A)⁻¹*Q₂+2*U*L*G₀*V₂+U^2*K*Cp*G₀*V₁
    let Cq := K*Cp^2*W+2*L*Cp*D₁+2*B
    let Cr := (2*K*Cp*Cy+(M*Cp^2+K*Cq)*G₀)*W+(2*L*Cy+2*K*Cp*G₀)*D₁+2*L*G₀
    let Cs := (2*K*G₀*Cy+(M*G₀^2+K*H₀)*Cp)*W+(K*G₀^2+L*H₀)*D₁
    let impulse : C(I,ℝ) := (Real.sqrt A)⁻¹ • timePrimitiveContinuousMap hT (q*k)
    let Dh := fun H : ℝ × ℝ → C(I,ℝ) => fun z => fderiv ℝ H z ((1 : ℝ),0)
    let Dg := fun H : ℝ × ℝ → C(I,ℝ) => fun z => fderiv ℝ H z ((0 : ℝ),1)
    ∀ g (t : I),
      let size := ‖noise+g • impulse‖+κ+Real.sqrt Ak
      let p := ((0 : ℝ),g)
      |Dh X p t| ≤ Cp*size ∧ |Dh (Dg X) p t| ≤ Cy*size ∧
      |Dh (Dh X) p t| ≤ Cq*size^2 ∧
      |Dh (Dh (Dg X)) p t| ≤ Cr*size^2 ∧ |Dg (Dg (Dh X)) p t| ≤ Cs*size := by
  intro I cl A loading hApos hEq κ V₂ Q₂ V₁ Ak W D₁ G₀ H₀ Cp Cy Cq Cr Cs impulse Dh Dg g t size p
  let E := C(I,ℝ)
  have diffH {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (θ z : ℝ) :
      deriv (fun r => F (r,z)) θ = Dh F (θ,z) := by
    have hP : HasDerivAt (fun r : ℝ => (r,z)) ((1 : ℝ),0) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ z)
    exact ((hF (θ,z)).hasFDerivAt.comp_hasDerivAt θ hP).deriv
  have diffG {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (θ z : ℝ) :
      deriv (fun r => F (θ,r)) z = Dg F (θ,z) := by
    have hP : HasDerivAt (fun r : ℝ => (θ,r)) ((0 : ℝ),1) z :=
      (hasDerivAt_const z θ).prodMk (hasDerivAt_id z)
    exact ((hF (θ,z)).hasFDerivAt.comp_hasDerivAt z hP).deriv
  have hDh : ContDiff ℝ 2 (Dh X) := (hX.contDiff_fderiv_apply (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)
  have hDg : ContDiff ℝ 2 (Dg X) := (hX.contDiff_fderiv_apply (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)
  have hDhhg : ContDiff ℝ 1 (Dh (Dg X)) := (hDg.contDiff_fderiv_apply (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)
  have hDgh : ContDiff ℝ 1 (Dg (Dh X)) := (hDh.contDiff_fderiv_apply (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)
  have hP₀ : deriv (fun θ => X (θ,g)) = fun θ => Dh X (θ,g) :=
    funext (fun θ => diffH (hX.differentiable (by norm_num)) θ g)
  have hP₁ : deriv (fun θ => Dg X (θ,g)) = fun θ => Dh (Dg X) (θ,g) :=
    funext (fun θ => diffH (hDg.differentiable (by norm_num)) θ g)
  have hY₁ : deriv (fun z => Dh X (0,z)) = fun z => Dg (Dh X) (0,z) :=
    funext (fun z => diffG (hDh.differentiable (by norm_num)) 0 z)
  have hHigh := varianceClock_affine_height_cell_directional_budgets hT u k q V input noise X ha hX hSign hV hq
    hU hB hL hK hM hu hA hApos hEq g t
  change |deriv (fun θ => X (θ,g)) 0 t| ≤ Cp*size ∧ |deriv (fun θ => Dg X (θ,g)) 0 t| ≤ Cy*size ∧
    |deriv (deriv (fun θ => X (θ,g))) 0 t| ≤ Cq*size^2 ∧
    |deriv (deriv (fun θ => Dg X (θ,g))) 0 t| ≤ Cr*size^2 ∧
    |deriv (deriv (fun z => Dh X (0,z))) g t| ≤ Cs*size at hHigh
  rwa [hP₀,hP₁,hY₁,diffH (hDh.differentiable (by norm_num)),
    diffH (hDhhg.differentiable (by norm_num)),diffG (hDgh.differentiable (by norm_num))] at hHigh

end DufetelleMath.MathematicalFinance
