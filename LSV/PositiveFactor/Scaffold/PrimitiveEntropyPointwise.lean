/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveDerivativeValues
import LSV.PositiveFactor.Scaffold.EntropyMomentEnvelope

/-! close the primitive entropy envelope at the level of the explicit
Borel fields. The only inverse-square term retains epsilon. -/
open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston

/-- Split the exponential envelope on either side of z=0. -/
theorem positive_exp_source_split (z ε M lam : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) :
    (M*Real.exp ((1+lam)*max z 0))^2*(1/Real.exp z+ε/(Real.exp z)^2) ≤
      M^2*(1/Real.exp z+ε/(Real.exp z)^2+2*Real.exp ((1+2*lam)*z)) := by
  apply positive_principal_split (Real.exp z) ε _ (M^2) _ (Real.exp_pos _) he he1
    (sq_nonneg _) (Real.exp_pos _).le
  · intro h
    have hz : z ≤ 0 := Real.exp_le_one_iff.mp h
    simp [max_eq_right hz]
  · intro h
    have hz : 0 ≤ z := Real.one_le_exp_iff.mp h
    calc
      _ = M^2 * Real.exp (2*((1+lam)*z)) := by rw [max_eq_left hz,mul_pow,pow_two (Real.exp _),← Real.exp_add, two_mul]
      _ = M^2 * Real.exp z * Real.exp ((1+2*lam)*z) := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring
      _ ≤ _ := le_rfl

/-- Squared derivative envelope, without an inverse-square defect. -/
theorem positive_exp_derivative_split (z M d : ℝ) :
    (M*Real.exp (d*max z 0))^2/Real.exp z ≤
      M^2*(1/Real.exp z+Real.exp ((2*d)*z)) := by
  apply positive_derivative_split (Real.exp z) _ (M^2) _ (Real.exp_pos _) (sq_nonneg _) (Real.exp_pos _).le
  · intro h
    have hz : z ≤ 0 := Real.exp_le_one_iff.mp h
    simp [max_eq_right hz]
  · intro h
    have hz : 0 ≤ z := Real.one_le_exp_iff.mp h
    calc
      _ = M^2 * Real.exp (2*(d*z)) := by rw [max_eq_left hz,mul_pow,pow_two (Real.exp _),← Real.exp_add, two_mul]
      _ = M^2 * Real.exp ((2*d)*z) := by congr 2 <;> ring
      _ ≤ _ := le_rfl

variable {a : LocalVariance} {P : PositiveParameters}

/-- Bound |mu/s| with a constant on z<=0 and the exact positive rate
1+lambda on z>=0. This is stronger than a symmetric Gaussian envelope. -/
def PositiveParameters.muRatioConstant (P : PositiveParameters) : ℝ :=
  2*P.Cmu/P.sMinus*Real.exp (P.lambda*Real.log 2)

theorem PositiveParameters.muRatioConstant_nonneg (P : PositiveParameters) : 0 ≤ P.muRatioConstant := by
  unfold PositiveParameters.muRatioConstant
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) P.Cmu_nonneg) P.sMinus_pos.le) (Real.exp_pos _).le

theorem PositiveInput.mu_ratio_bound (F : PositiveInput a P) (t : ℝ)
    (ht : t ∈ Icc 0 a.T) (z : ℝ) :
    |F.mu (t,Real.exp z)/F.s (t,Real.exp z)| ≤ P.muRatioConstant*Real.exp ((1+P.lambda)*max z 0) := by
  let y := Real.exp z
  have hy : 0 < y := Real.exp_pos _
  have hs := F.s_pos t ht y hy
  have hpow : 0 < (1+y)^P.lambda := Real.rpow_pos_of_pos (by positivity) _
  have hlow := (F.P2_values t ht y hy).1
  have hinv : (F.s (t,y))⁻¹ ≤ (1+y)^P.lambda/P.sMinus := by
    rw [← one_div]
    apply (div_le_iff₀ hs).mpr
    rw [show (1+y)^P.lambda/P.sMinus*F.s (t,y) = ((1+y)^P.lambda*F.s (t,y))/P.sMinus by ring]
    apply (le_div_iff₀ P.sMinus_pos).mpr
    simpa only [one_mul,mul_one,mul_comm] using (div_le_iff₀ hpow).mp hlow
  have hmu : |F.mu (t,y)| ≤ P.Cmu*(2*Real.exp (max z 0)) :=
    (F.P1 t ht y hy).2.trans (mul_le_mul_of_nonneg_left (positive_one_add_exp_bound z) P.Cmu_nonneg)
  change |F.mu (t,y)/F.s (t,y)| ≤ _
  rw [abs_div,abs_of_pos hs,div_eq_mul_inv]
  calc
    _ ≤ (P.Cmu*(2*Real.exp (max z 0)))*((1+y)^P.lambda/P.sMinus) :=
      mul_le_mul hmu hinv (inv_nonneg.mpr hs.le) (mul_nonneg P.Cmu_nonneg (by positivity))
    _ ≤ (P.Cmu*(2*Real.exp (max z 0)))*(Real.exp (P.lambda*(Real.log 2+max z 0))/P.sMinus) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (positive_one_add_exp_rpow z P.lambda P.lambda_nonneg) P.sMinus_pos.le) (mul_nonneg P.Cmu_nonneg (by positivity))
    _ = _ := by
      unfold PositiveParameters.muRatioConstant
      rw [show P.lambda*(Real.log 2+max z 0)=P.lambda*Real.log 2+P.lambda*max z 0 by ring,Real.exp_add,
        show (1+P.lambda)*max z 0=max z 0+P.lambda*max z 0 by ring,Real.exp_add]
      ring

theorem PositiveParameters.derivative_envelope_upper (P : PositiveParameters) (z : ℝ) :
    P.derivativeEnvelope z ≤ (2*P.L)*Real.exp (P.d*max z 0) := by
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left z 0) P.d_nonneg)
  have h1 := Real.one_le_exp (mul_nonneg P.d_nonneg (le_max_right z 0))
  unfold PositiveParameters.derivativeEnvelope
  nlinarith only [mul_nonneg P.L_nonneg (sub_nonneg.mpr he),mul_nonneg P.L_nonneg (sub_nonneg.mpr h1)]

/-- Constants are independent of epsilon, time, price and the log factor. -/
def PositiveParameters.entropyNumeratorConstant (P : PositiveParameters) : ℝ :=
  (P.rhoStar+P.sPlus)*(2*P.L)+P.rhoStar*P.sPlus*(2*P.L+1)/2

def PositiveParameters.entropyEnvelopeConstant (P : PositiveParameters) : ℝ :=
  3*P.entropyNumeratorConstant^2+6*P.muRatioConstant^2+3*(2*P.L)^2+
    (2*P.rhoStar^2+3)*P.sPlus^2/4

theorem PositiveParameters.entropyEnvelopeConstant_nonneg (P : PositiveParameters) :
    0 ≤ P.entropyEnvelopeConstant := by unfold PositiveParameters.entropyEnvelopeConstant; positivity

/-- This is the actual sum of squares evaluated with the candidate fields.
The weak identity of these fields is not required for this algebra. -/
def PositiveDirectionalValues.entropyH {F : PositiveInput a P} (V : PositiveDirectionalValues F)
    (n : ℕ) (w : CoefficientSpace) : ℝ :=
  let u := (w.1,w.2.2)
  let K := F.logRho w*V.etaY n u+F.logEta n u*V.Ry w+F.logRho w*F.logEta n u/2*V.ellY w
  let D := F.logDrift n u/F.logEta n u-V.etaY n u
  K^2+D^2

theorem PositiveDirectionalValues.entropyH_bound {F : PositiveInput a P} (V : PositiveDirectionalValues F)
    (n : ℕ) (w : CoefficientSpace) (ht : w.1 ∈ Icc 0 a.T) :
    V.entropyH n w ≤ P.entropyEnvelopeConstant*(1+Real.exp ((1+2*P.lambda)*w.2.2)+
      Real.exp ((2*P.d)*w.2.2)+Real.exp (-1*w.2.2)+epsilon n*Real.exp (-2*w.2.2)) := by
  let z := w.2.2
  let y := Real.exp z
  let u := (w.1,z)
  let s := F.s (w.1,y)
  let m := F.mu (w.1,y)
  let R := P.rhoStar
  let S := P.sPlus
  let rho := F.logRho w
  let Sy := V.Sy u
  let Ry := V.Ry w
  let ell := V.ellY w
  let e := epsilon n
  let q := Real.sqrt (y+e)
  let E := Real.exp (P.d*max z 0)
  let W := (2*P.L)*E
  let G := P.entropyNumeratorConstant*E
  let M := P.muRatioConstant*Real.exp ((1+P.lambda)*max z 0)
  let N := rho*Sy+s*Ry+rho*s*(ell-1)/2
  have hy : 0 < y := Real.exp_pos _
  have he : 0 < e := epsilon_pos n
  have hq : 0 < q := Real.sqrt_pos.mpr (add_pos hy he)
  have hq2 : q^2=y+e := Real.sq_sqrt (add_pos hy he).le
  have hs : 0 < s := F.s_pos w.1 ht y hy
  have hS : 0 ≤ S := P.sPlus_pos.le
  have hR : 0 ≤ R := P.rhoStar_nonneg
  have hσ : s ≤ S := (F.P2_values w.1 ht y hy).2
  have hρ : |rho| ≤ R := F.P4_values w.1 ht w.2.1 y hy
  have hW : 0 ≤ W := by dsimp [W,E]; exact mul_nonneg (mul_nonneg (by norm_num) P.L_nonneg) (Real.exp_pos _).le
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg P.d_nonneg (le_max_right z 0))
  have hG : 0 ≤ G := by
    dsimp [G,PositiveParameters.entropyNumeratorConstant,E]
    have := P.L_nonneg
    have := P.rhoStar_nonneg
    have := P.sPlus_pos
    positivity
  have hM : 0 ≤ M := mul_nonneg P.muRatioConstant_nonneg (Real.exp_pos _).le
  have hSy : |Sy| ≤ W := (V.Sy_bound u).trans (P.derivative_envelope_upper z)
  have hRy : |Ry| ≤ W := (V.Ry_bound w).trans (P.derivative_envelope_upper z)
  have hell : |ell| ≤ W := (V.Ly_bound u).trans (P.derivative_envelope_upper z)
  have hN : |N| ≤ G := by
    have hb := positive_entropy_numerator_bound rho s Sy Ry ell R S W hR hS hW hρ
      (by rwa [abs_of_pos hs]) hSy hRy hell
    apply hb.trans
    dsimp [G,W,PositiveParameters.entropyNumeratorConstant,R,S]
    nlinarith only [mul_nonneg (mul_nonneg P.rhoStar_nonneg P.sPlus_pos.le) (sub_nonneg.mpr hE)]
  have hmain := positive_entropy_H_envelope m s rho N Sy y e q M G W R S hy hs hq he.le hq2 hM hG hW hR hS
    (F.mu_ratio_bound w.1 ht z) hN hSy hρ hσ
  obtain ⟨hK,hD⟩ := positive_entropy_source_identity m s rho Sy Ry ell y e q hy hs hq hq2
  have hid : V.entropyH n w = (N/q+rho*(s*e/(2*q^3)))^2+(m*q/(s*y)-Sy/q-s*e/(2*q^3))^2 := by
    change (rho*(Sy/q-s*y/(2*q^3))+(s/q)*Ry+rho*(s/q)/2*ell)^2+
      ((m/y-(s/q)^2/2)/(s/q)-(Sy/q-s*y/(2*q^3)))^2 = _
    rw [hK,hD]
  rw [hid]
  apply hmain.trans
  have hbM := positive_exp_source_split z e P.muRatioConstant P.lambda he.le (positive_epsilon_le_one n)
  have hbG := positive_exp_derivative_split z P.entropyNumeratorConstant P.d
  have hbW := positive_exp_derivative_split z (2*P.L) P.d
  let pos := Real.exp ((1+2*P.lambda)*z)
  let der := Real.exp ((2*P.d)*z)
  let inv := 1/y
  let defect := e/y^2
  let total := 1+pos+der+inv+defect
  have hp : 0 ≤ pos := (Real.exp_pos _).le
  have hd : 0 ≤ der := (Real.exp_pos _).le
  have hi : 0 ≤ inv := one_div_nonneg.mpr hy.le
  have hde : 0 ≤ defect := div_nonneg he.le (sq_nonneg _)
  have htot : 0 ≤ total := by dsimp [total]; linarith only [hp,hd,hi,hde]
  have hM' : P.muRatioConstant^2*(inv+defect+2*pos) ≤ 2*P.muRatioConstant^2*total := by
    dsimp [total]
    nlinarith only [mul_nonneg (sq_nonneg P.muRatioConstant) hp,
      mul_nonneg (sq_nonneg P.muRatioConstant) hd,mul_nonneg (sq_nonneg P.muRatioConstant) hi,
      mul_nonneg (sq_nonneg P.muRatioConstant) hde,sq_nonneg P.muRatioConstant]
  have hG' : P.entropyNumeratorConstant^2*(inv+der) ≤ P.entropyNumeratorConstant^2*total :=
    mul_le_mul_of_nonneg_left (by dsimp [total]; linarith) (sq_nonneg _)
  have hW' : (2*P.L)^2*(inv+der) ≤ (2*P.L)^2*total :=
    mul_le_mul_of_nonneg_left (by dsimp [total]; linarith) (sq_nonneg _)
  have hcorr : (2*R^2+3)*(S^2/(4*y)) ≤ ((2*R^2+3)*S^2/4)*total := by
    have heq : S^2/(4*y)=S^2/4*inv := by dsimp [inv]; ring
    calc
      _ = ((2*R^2+3)*S^2/4)*inv := by rw [heq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [total]; linarith) (by positivity)
  have hinv : inv=Real.exp (-1*z) := by dsimp [inv,y]; rw [neg_mul,one_mul,Real.exp_neg,one_div]
  have hdefect : defect=e*Real.exp (-2*z) := by
    dsimp [defect,y]
    rw [show (-2:ℝ)*z=-(2*z) by ring,Real.exp_neg,two_mul,Real.exp_add]
    ring
  have htotal : total=1+Real.exp ((1+2*P.lambda)*z)+Real.exp ((2*P.d)*z)+Real.exp (-1*z)+e*Real.exp (-2*z) := by
    dsimp [total,pos,der]; rw [hinv,hdefect]
  change 2*G^2/y+3*M^2*(1/y+e/y^2)+3*W^2/y+(2*R^2+3)*(S^2/(4*y)) ≤ _
  rw [← htotal]
  have hMb : M^2*(inv+defect) ≤ 2*P.muRatioConstant^2*total := (by
    calc
      _ ≤ P.muRatioConstant^2*(inv+defect+2*pos) := hbM
      _ ≤ _ := hM')
  have hGb : G^2/y ≤ P.entropyNumeratorConstant^2*total := hbG.trans hG'
  have hWb : W^2/y ≤ (2*P.L)^2*total := hbW.trans hW'
  have hextra := mul_nonneg (sq_nonneg P.entropyNumeratorConstant) htot
  unfold PositiveParameters.entropyEnvelopeConstant
  dsimp [R,S] at hcorr ⊢
  change M^2*(1/y+e/y^2) ≤ _ at hMb
  have hG₂ := mul_le_mul_of_nonneg_left hGb (show 0 ≤ (2 : ℝ) by norm_num)
  have hM₃ := mul_le_mul_of_nonneg_left hMb (show 0 ≤ (3 : ℝ) by norm_num)
  have hW₃ := mul_le_mul_of_nonneg_left hWb (show 0 ≤ (3 : ℝ) by norm_num)
  have hSum := add_le_add (add_le_add (add_le_add hG₂ hM₃) hW₃) hcorr
  have hSum' := hSum.trans (le_add_of_nonneg_right hextra)
  convert hSum' using 1 <;> ring

end
end LSV.PositiveFactor.Scaffold
