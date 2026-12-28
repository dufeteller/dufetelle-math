/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiHigherJets
import DufetelleMath.MathematicalFinance.VarianceClockReservedGaussianSmooth
import DufetelleMath.MathematicalFinance.LampertiDirectionalBudgets

/-! Higher height and reserve variations of the variance-clock flow. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

/-- The remaining jets used by the Gaussian density score on an affine
variance-clock height line. All three equations use the same damping.
The square-height forcing uses the weighted occupation `k² V`. -/
theorem varianceClock_affine_higher_height_jet_equations
    {T : ℝ} (hT : 0 ≤ T) (u k q V input noise : C(Icc (0 : ℝ) T,ℝ))
    (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ)) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 3 a) (hX : ContDiff ℝ 3 X) :
    let cl := projIcc 0 T hT
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    let loading := fun (v : C(Icc (0 : ℝ) T,ℝ)) (t : Icc (0 : ℝ) T) =>
      (∫ r in (0 : ℝ)..t.val,v (cl r)*q (cl r))/Real.sqrt A
    (∀ θ g t, X (θ,g) t = input t+θ*noise t+g*loading (u+θ • k) t-
      ∫ r in (0 : ℝ)..t.val,((u+θ • k) (cl r))^2*V (cl r)*a (X (θ,g) (cl r))) →
    ∀ g (t : Icc (0 : ℝ) T),
      let X₁ := fun θ => X (θ,g)
      let X₂ := fun z => X (0,z)
      let G := fun θ => fderiv ℝ X (θ,g) ((0 : ℝ),1)
      let P := fun z => fderiv ℝ X (0,z) ((1 : ℝ),0)
      let Q := deriv (deriv X₁) 0
      let R := deriv (deriv G) 0
      let S := deriv (deriv P) g
      let a₁ := deriv a
      let a₂ := deriv a₁
      let a₃ := deriv a₂
      let weight := fun s : Icc (0 : ℝ) T => (u s)^2*V s
      let weight₁ := fun s : Icc (0 : ℝ) T => 2*u s*k s*V s
      let weight₂ := fun s : Icc (0 : ℝ) T => 2*(k s)^2*V s
      Q t = -(∫ r in (0 : ℝ)..t.val,
        let s := cl r
        let x := X (0,g) s
        weight s*a₁ x*Q s+2*weight₁ s*a₁ x*deriv X₁ 0 s+
          weight s*a₂ x*(deriv X₁ 0 s)^2+weight₂ s*a x) ∧
      R t = -(∫ r in (0 : ℝ)..t.val,
        let s := cl r
        let x := X (0,g) s
        weight s*a₁ x*R s+2*(weight₁ s*a₁ x+weight s*a₂ x*deriv X₁ 0 s)*deriv G 0 s+
          (weight₂ s*a₁ x+2*weight₁ s*a₂ x*deriv X₁ 0 s+
            weight s*(a₃ x*(deriv X₁ 0 s)^2+a₂ x*Q s))*G 0 s) ∧
      S t = -(∫ r in (0 : ℝ)..t.val,
        let s := cl r
        let x := X (0,g) s
        let Y := deriv P g s
        let G₀ := deriv X₂ g s
        let H := deriv (deriv X₂) g s
        weight s*a₁ x*S s+2*weight s*a₂ x*G₀*Y+
          (weight s*(a₃ x*G₀^2+a₂ x*H))*P g s+
          weight₁ s*(a₂ x*G₀^2+a₁ x*H)) := by
  intro cl A loading hEq g t X₁ X₂ G P Q R S a₁ a₂ a₃ weight weight₁ weight₂
  let E := C(Icc (0 : ℝ) T,ℝ)
  let u₁ := fun θ : ℝ => u+θ • k
  let w := fun θ => u₁ θ*u₁ θ*V
  let J := fun θ : ℝ => input+θ • noise
  let op : E →L[ℝ] E := (Real.sqrt A)⁻¹ •
    (timePrimitiveContinuousMap hT ∘L ContinuousLinearMap.mul ℝ E q)
  let D := fun θ => op (u₁ θ)
  let I := fun θ => J θ+g • D θ
  have hU : ContDiff ℝ 2 u₁ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hJ : ContDiff ℝ 2 J := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hD : ContDiff ℝ 2 D := op.contDiff.comp hU
  have hw : ContDiff ℝ 2 w := (hU.mul hU).mul contDiff_const
  have hI : ContDiff ℝ 2 I := hJ.add (hD.const_smul g)
  have hUd (θ : ℝ) : HasDerivAt u₁ k θ := by
    change HasDerivAt ((fun _ : ℝ => u)+fun v => v • k) k θ
    simpa only [id_eq,one_smul,zero_add] using
      (hasDerivAt_const θ u).add ((hasDerivAt_id θ).smul_const k)
  have hJd (θ : ℝ) : HasDerivAt J noise θ := by
    change HasDerivAt ((fun _ : ℝ => input)+fun v => v • noise) noise θ
    simpa only [id_eq,one_smul,zero_add] using
      (hasDerivAt_const θ input).add ((hasDerivAt_id θ).smul_const noise)
  have hDd (θ : ℝ) : HasDerivAt D (op k) θ := op.hasFDerivAt.comp_hasDerivAt θ (hUd θ)
  have hD₁ : deriv D = fun _ => op k := funext (fun θ => (hDd θ).deriv)
  have hI₁ : deriv I = fun _ => noise+g • op k := by
    funext θ
    exact ((hJd θ).add ((hDd θ).const_smul g)).deriv
  have hW (θ : ℝ) : deriv w θ = (2 : E)*u₁ θ*k*V := by
    have h := ((hUd θ).mul (hUd θ)).mul (hasDerivAt_const θ V)
    rw [show deriv w θ = _ from h.deriv]
    ext s
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,mul_zero,add_zero]
    change (k s*u₁ θ s+u₁ θ s*k s)*V s = 2*u₁ θ s*k s*V s
    ring
  have hW₂ : deriv (deriv w) 0 = (2 : E)*k*k*V := by
    rw [funext hW]
    have h := (((hasDerivAt_const (0 : ℝ) (2 : E)).mul (hUd 0)).mul
      (hasDerivAt_const (0 : ℝ) k)).mul (hasDerivAt_const (0 : ℝ) V)
    change HasDerivAt (fun x => (2 : E)*u₁ x*k*V) _ 0 at h
    rw [h.deriv]
    simp only [zero_mul,mul_zero,zero_add,add_zero]
  have hu₀ : u₁ 0 = u := by simp [u₁]
  have hw₀ (s : Icc (0 : ℝ) T) : w 0 s = weight s := by simp [w,hu₀,weight,pow_two]
  have hw₁ (s : Icc (0 : ℝ) T) : deriv w 0 s = weight₁ s := by rw [hW,hu₀]; rfl
  have hw₂ (s : Icc (0 : ℝ) T) : deriv (deriv w) 0 s = weight₂ s := by
    rw [hW₂]
    change 2*k s*k s*V s = 2*(k s)^2*V s
    ring
  have hop (v : E) (s : Icc (0 : ℝ) T) : op v s = loading v s := by
    change (Real.sqrt A)⁻¹*(∫ r in (0 : ℝ)..s.val,q (cl r)*v (cl r)) = _
    rw [show (∫ r in (0 : ℝ)..s.val,q (cl r)*v (cl r)) =
      ∫ r in (0 : ℝ)..s.val,v (cl r)*q (cl r) from intervalIntegral.integral_congr (fun r _ => mul_comm _ _)]
    dsimp only [loading]
    rw [mul_comm,div_eq_mul_inv]
  have he (θ z : ℝ) (s : Icc (0 : ℝ) T) :
      X (θ,z) s = J θ s+z*D θ s-∫ r in (0 : ℝ)..s.val,w θ (cl r)*a (X (θ,z) (cl r)) := by
    change X (θ,z) s = J θ s+z*op (u₁ θ) s-_
    rw [hop]
    simpa only [J,w,u₁,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.mul_apply,pow_two] using hEq θ z s
  have hX₁ : ContDiff ℝ 2 X₁ := (hX.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have he₁ (θ : ℝ) (s : Icc (0 : ℝ) T) :
      X₁ θ s = I θ s-∫ r in (0 : ℝ)..s.val,w θ (cl r)*a (X₁ θ (cl r)) := he θ g s
  have hQ := lamperti_height_second_derivative_eq hT I w X₁ (ha.of_le (by norm_num)) hX₁ hw hI he₁ 0 t
  have hR := lamperti_height_height_reserve_derivative_eq hT J D w X ha hX hw hD he g 0 t
  have hS := lamperti_height_reserve_reserve_derivative_eq hT J D w X ha hX
    (hJ.differentiable (by norm_num)) (hD.differentiable (by norm_num)) (hw.differentiable (by norm_num)) he 0 g t
  refine ⟨?_,?_,?_⟩
  · simpa only [hI₁,deriv_const,ContinuousMap.zero_apply,zero_sub,cl,hw₀,hw₁,hw₂] using hQ
  · simpa only [hD₁,deriv_const,ContinuousMap.zero_apply,zero_sub,cl,hw₀,hw₁,hw₂] using hR
  · simpa only [cl,hw₀,hw₁] using hS

/-- On a reserved variance-clock cell, the higher response bounds apply
to the actual endpoint and path jets of an affine height perturbation. -/
theorem varianceClock_affine_higher_height_jet_budgets
    {T : ℝ} (hT : 0 ≤ T) (u k q V input noise : C(Icc (0 : ℝ) T,ℝ))
    (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ)) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 3 a) (hX : ContDiff ℝ 3 X)
    (hSign : ∀ x, 0 ≤ deriv a x) (hV : ∀ s, 0 ≤ V s)
    {U B L K M : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hu : ∀ s, |u s| ≤ U)
    (hA : ∀ x, |a x| ≤ B ∧ |deriv a x| ≤ L ∧
      |deriv (deriv a) x| ≤ K ∧ |deriv (deriv (deriv a)) x| ≤ M) :
    let cl := projIcc 0 T hT
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    let loading := fun (v : C(Icc (0 : ℝ) T,ℝ)) (t : Icc (0 : ℝ) T) =>
      (∫ r in (0 : ℝ)..t.val,v (cl r)*q (cl r))/Real.sqrt A
    (∀ θ z t, X (θ,z) t = input t+θ*noise t+z*loading (u+θ • k) t-
      ∫ r in (0 : ℝ)..t.val,((u+θ • k) (cl r))^2*V (cl r)*a (X (θ,z) (cl r))) →
    ∀ g : ℝ,
      let X₁ := fun θ => X (θ,g)
      let X₂ := fun z => X (0,z)
      let G := fun θ => fderiv ℝ X (θ,g) ((0 : ℝ),1)
      let P := fun z => fderiv ℝ X (0,z) ((1 : ℝ),0)
      let Q := deriv (deriv X₁) 0
      let R := deriv (deriv G) 0
      let S := deriv (deriv P) g
      let κ := Real.sqrt (∫ r in (0 : ℝ)..T,(k (cl r))^2)
      let W := U^2*(∫ r in (0 : ℝ)..T,V (cl r))
      let W₁ := (2*U*Real.sqrt (∫ r in (0 : ℝ)..T,(V (cl r))^2))*κ
      let W₂ := 2*(∫ r in (0 : ℝ)..T,(k (cl r))^2*V (cl r))
      ∀ {P₀ Y₀ G₀ H₀ : ℝ}, 0 ≤ P₀ → 0 ≤ Y₀ → 0 ≤ G₀ → 0 ≤ H₀ →
        (∀ t, |deriv X₁ 0 t| ≤ P₀ ∧ |deriv G 0 t| ≤ Y₀ ∧
          |deriv X₂ g t| ≤ G₀ ∧ |deriv (deriv X₂) g t| ≤ H₀) →
      let Q₀ := K*P₀^2*W+2*L*P₀*W₁+B*W₂
      let R₀ := (2*K*P₀*Y₀+(M*P₀^2+K*Q₀)*G₀)*W+(2*L*Y₀+2*K*P₀*G₀)*W₁+L*G₀*W₂
      let S₀ := (2*K*G₀*Y₀+(M*G₀^2+K*H₀)*P₀)*W+(K*G₀^2+L*H₀)*W₁
      ∀ t : Icc (0 : ℝ) T, |Q t| ≤ Q₀ ∧ |R t| ≤ R₀ ∧ |S t| ≤ S₀ := by
  intro cl A loading hEq g X₁ X₂ G P Q R S κ W W₁ W₂ P₀ Y₀ G₀ H₀ hP₀ hY₀ hG₀ hH₀
    hJets Q₀ R₀ S₀ t
  let E := C(Icc (0 : ℝ) T,ℝ)
  let extend := fun (f : E) (s : ℝ) => f (cl s)
  let c₀ := extend (X (0,g))
  let a₀ := a ∘ c₀
  let a₁ := deriv a ∘ c₀
  let a₂ := deriv (deriv a) ∘ c₀
  let a₃ := deriv (deriv (deriv a)) ∘ c₀
  let w := fun r : ℝ => (u (cl r))^2*V (cl r)
  let u₁ := fun r : ℝ => 2*u (cl r)*k (cl r)*V (cl r)
  let u₂ := fun r : ℝ => 2*(k (cl r))^2*V (cl r)
  have hc (f : E) : Continuous (extend f) := f.continuous.comp continuous_projIcc
  have ha₁' : ContDiff ℝ 2 (deriv a) := (show ContDiff ℝ (2+1) a from ha).deriv'
  have ha₂' : ContDiff ℝ 1 (deriv (deriv a)) := (show ContDiff ℝ (1+1) (deriv a) from ha₁').deriv'
  have ha₀ : Continuous a₀ := ha.continuous.comp (hc _)
  have ha₁ : Continuous a₁ := ha₁'.continuous.comp (hc _)
  have ha₂ : Continuous a₂ := ha₂'.continuous.comp (hc _)
  have ha₃ : Continuous a₃ := (ha₂'.continuous_deriv le_rfl).comp (hc _)
  have hw : Continuous w := ((hc u).pow 2).mul (hc V)
  have hu₁ : Continuous u₁ := (((continuous_const.mul (hc u)).mul (hc k)).mul (hc V))
  have hu₂ : Continuous u₂ := (continuous_const.mul ((hc k).pow 2)).mul (hc V)
  have hDamp (s : ℝ) (_ : s ∈ Icc 0 T) : 0 ≤ w s*a₁ s :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hV _)) (hSign _)
  have hA' (s : ℝ) (_ : s ∈ Icc 0 T) : |a₁ s| ≤ L ∧ |a₂ s| ≤ K ∧ |a₃ s| ≤ M := (hA (c₀ s)).2
  have htVal (s : ℝ) (hs : s ∈ Icc 0 T) : (cl s).val = s := congrArg Subtype.val (projIcc_of_mem hT hs)
  obtain ⟨hW,hW₁,hW₂⟩ := varianceClock_higher_height_weight_budgets hT hU
    (extend u) (extend k) (extend V) (hc u) (hc k) (hc V) (fun r => hV (cl r)) (fun r _ => hu (cl r))
  have hW₂' : (∫ s in (0 : ℝ)..T,|u₂ s|) ≤ W₂ := hW₂.le
  have hQ₀ : 0 ≤ Q₀ := by
    have hWn : 0 ≤ W := mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg_of_forall hT (fun r => hV (cl r)))
    have hW₁n : 0 ≤ W₁ := by dsimp only [W₁,κ]; positivity
    have hW₂n : 0 ≤ W₂ := by
      dsimp only [W₂]
      exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg_of_forall hT
        (fun r => mul_nonneg (sq_nonneg _) (hV (cl r))))
    dsimp only [Q₀]
    positivity
  have hG' : G 0 = deriv X₂ g := by
    have hEmbed : HasDerivAt (fun z : ℝ => ((0 : ℝ),z)) ((0 : ℝ),1) g :=
      (hasDerivAt_const g (0 : ℝ)).prodMk (hasDerivAt_id g)
    exact ((hX.differentiable (by norm_num) (0,g)).hasFDerivAt.comp_hasDerivAt g hEmbed).deriv.symm
  have hY' : deriv P g = deriv G 0 := deriv_height_reserve_eq_deriv_reserve_height (hX.of_le (by norm_num)) 0 g
  have hJ := varianceClock_affine_higher_height_jet_equations hT u k q V input noise X ha hX hEq g
  have hQB := abs_lamperti_second_height_response_le w u₁ u₂ a₀ a₁ a₂ (extend (deriv X₁ 0)) (extend Q)
    hw hu₁ hu₂ ha₀ ha₁ ha₂ (hc _) (hc _) hB hL hK hP₀ hDamp (fun r hr =>
      ⟨(hA _).1,(hA' r hr).1,(hA' r hr).2.1,(hJets (cl r)).1⟩) hW hW₁ hW₂' (fun r hr => by
        have h := (hJ (cl r)).1
        rw [htVal r hr] at h
        exact h)
  have hRB := abs_lamperti_height_height_reserve_response_le w u₁ u₂ a₁ a₂ a₃
    (extend (deriv X₁ 0)) (extend Q) (extend (G 0)) (extend (deriv G 0)) (extend R)
    hw hu₁ hu₂ ha₁ ha₂ ha₃ (hc _) (hc _) (hc _) (hc _) (hc _) hL hK hM hP₀ hQ₀ hG₀ hY₀ hDamp hA'
    (fun r hr => ⟨(hJets (cl r)).1,hQB r hr,by rw [hG']; exact (hJets (cl r)).2.2.1,
      (hJets (cl r)).2.1⟩) hW hW₁ hW₂' (fun r hr => by
        have h := (hJ (cl r)).2.1
        rw [htVal r hr] at h
        exact h)
  have hP' : P g = deriv X₁ 0 := by
    have hEmbed : HasDerivAt (fun x : ℝ => (x,g)) ((1 : ℝ),0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 g)
    exact ((hX.differentiable (by norm_num) (0,g)).hasFDerivAt.comp_hasDerivAt 0 hEmbed).deriv.symm
  have hSB := abs_lamperti_height_reserve_reserve_response_le w u₁ a₁ a₂ a₃
    (extend (P g)) (extend (deriv X₂ g)) (extend (deriv (deriv X₂) g)) (extend (deriv P g)) (extend S)
    hw hu₁ ha₁ ha₂ ha₃ (hc _) (hc _) (hc _) (hc _) (hc _) hL hK hM hP₀ hG₀ hH₀ hY₀ hDamp hA'
    (fun r _ => ⟨by rw [hP']; exact (hJets (cl r)).1,(hJets (cl r)).2.2.1,(hJets (cl r)).2.2.2,
      by rw [hY']; exact (hJets (cl r)).2.1⟩) hW hW₁ (fun r hr => by
        have h := (hJ (cl r)).2.2
        rw [htVal r hr] at h
        exact h)
  have ht : cl t.val = t := projIcc_val hT t
  simpa only [extend,ht] using And.intro (hQB t.val t.2) (And.intro (hRB t.val t.2) (hSB t.val t.2))

end DufetelleMath.MathematicalFinance
