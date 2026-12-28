/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiSmoothFlow
import DufetelleMath.MathematicalFinance.DissipativeLampertiFlow

/-! Joint control and reserved-coordinate regularity of the variance-clock flow. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Joint differentiability in the control parameters and the reserved
Gaussian coordinate for the actual dissipative variance-clock equation.
The height and the residual additive path can vary with the parameters. -/
theorem exists_contDiff_varianceClock_reserved_flow
    {T : ℝ} (hT : 0 ≤ T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u input : E → C(Icc (0 : ℝ) T,ℝ)) (q V : C(Icc (0 : ℝ) T,ℝ))
    (hV : ∀ t, 0 ≤ V t) {n : ℕ} (hn : n ≠ 0) {a : ℝ → ℝ} (ha : ContDiff ℝ n a)
    (hu : ContDiff ℝ n u) (hInput : ContDiff ℝ n input) (hSign : ∀ z, 0 ≤ deriv a z)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B) :
    let P := C(Icc (0 : ℝ) T,ℝ)
    let cl := projIcc 0 T hT
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    ∃ X : E × ℝ → P, ContDiff ℝ n X ∧
      ∀ v g t, X (v,g) t = input v t+
        g*((∫ r in (0 : ℝ)..t.val,u v (cl r)*q (cl r))/Real.sqrt A)-
        ∫ r in (0 : ℝ)..t.val,(u v (cl r))^2*V (cl r)*a (X (v,g) (cl r)) := by
  intro P cl A
  let prim := timePrimitiveContinuousMap hT
  let J := fun p : E × ℝ => input p.1+p.2 • ((Real.sqrt A)⁻¹ • prim (u p.1*q))
  let w := fun p : E × ℝ => (u p.1)^2*V
  have hJ : ContDiff ℝ n J := by
    have hDu : ContDiff ℝ n (fun p : E × ℝ => u p.1*q) :=
      (hu.comp contDiff_fst).mul contDiff_const
    exact (hInput.comp contDiff_fst).add
      (contDiff_snd.smul ((prim.contDiff.comp hDu).const_smul _))
  have hw : ContDiff ℝ n w := ((hu.comp contDiff_fst).pow 2).mul contDiff_const
  have hw₀ (p : E × ℝ) (t : Icc (0 : ℝ) T) : 0 ≤ w p t :=
    mul_nonneg (sq_nonneg (u p.1 t)) (hV t)
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hOne : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  obtain ⟨flow,hC,hEq,_,_⟩ := exists_dissipativeLampertiFlow_continuous hT
    (fun z => ((ha.differentiable hn') z).hasDerivAt) (ha.continuous_deriv hOne)
    hSign hL hB hLip hBound
  let p : E × ℝ → P × {f : P // ∀ t, 0 ≤ f t} := fun s => (J s,⟨w s,hw₀ s⟩)
  let X := flow ∘ p
  have hX : Continuous X := hC.comp (hJ.continuous.prodMk (hw.continuous.subtype_mk _))
  have he (s : E × ℝ) (t : Icc (0 : ℝ) T) :
      X s t = J s t-∫ r in (0 : ℝ)..t.val,w s (cl r)*a (X s (cl r)) := hEq (p s) t
  refine ⟨X,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    exact contDiffAt_lampertiIntegralFlow_of_equation hT J w X s hn ha hJ.contDiffAt hw.contDiffAt
      hX.continuousAt (Eventually.of_forall he)
  · intro v g t
    rw [he]
    change input v t+g*((Real.sqrt A)⁻¹*(∫ r in (0 : ℝ)..t.val,u v (cl r)*q (cl r)))-_ = _
    congr 2
    simp only [div_eq_mul_inv]
    ring

/-- The first height derivative and its mixed Gaussian derivative for an
affine height shock have the explicit variance-clock forcing terms. -/
theorem varianceClock_affine_height_jet_equations
    {T : ℝ} (hT : 0 ≤ T) (u k q V input noise : C(Icc (0 : ℝ) T,ℝ))
    (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ))
    {a a' a'' : ℝ → ℝ} (ha : Continuous a) (ha' : Continuous a') (ha'' : Continuous a'')
    (hDa : ∀ z, HasDerivAt a (a' z) z) (hDa' : ∀ z, HasDerivAt a' (a'' z) z)
    (hX : ContDiff ℝ 2 X) :
    let cl := projIcc 0 T hT
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    let loading := fun (v : C(Icc (0 : ℝ) T,ℝ)) (t : Icc (0 : ℝ) T) =>
      (∫ r in (0 : ℝ)..t.val,v (cl r)*q (cl r))/Real.sqrt A
    (∀ θ g t, X (θ,g) t = input t+θ*noise t+g*loading (u+θ • k) t-
      ∫ r in (0 : ℝ)..t.val,((u+θ • k) (cl r))^2*V (cl r)*a (X (θ,g) (cl r))) →
    ∀ g : ℝ,
      let P := deriv (fun θ => X (θ,g)) 0
      let G := fun θ => fderiv ℝ X (θ,g) ((0 : ℝ),1)
      let Y := deriv G 0
      ∀ t : Icc (0 : ℝ) T,
        P t = noise t+g*loading k t-
          (∫ r in (0 : ℝ)..t.val,
            let s := cl r
            (u s)^2*V s*a' (X (0,g) s)*P s+2*u s*k s*V s*a (X (0,g) s)) ∧
        Y t = loading k t-
          ∫ r in (0 : ℝ)..t.val,
            let s := cl r
            (u s)^2*V s*a' (X (0,g) s)*Y s+
              V s*(2*u s*k s*a' (X (0,g) s)*G 0 s+(u s)^2*a'' (X (0,g) s)*P s*G 0 s) := by
  intro cl A loading hEq g P G Y t
  let E := C(Icc (0 : ℝ) T,ℝ)
  let u₁ := fun θ : ℝ => u+θ • k
  let w := fun θ => u₁ θ*u₁ θ*V
  let J := fun θ : ℝ => input+θ • noise
  let op : E →L[ℝ] E := (Real.sqrt A)⁻¹ •
    (timePrimitiveContinuousMap hT ∘L ContinuousLinearMap.mul ℝ E q)
  let D := fun θ => op (u₁ θ)
  have hU : HasDerivAt u₁ k (0 : ℝ) := by
    change HasDerivAt ((fun _ : ℝ => u)+fun θ => θ • k) _ _
    simpa only [id_eq,one_smul,zero_add] using
      (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const k)
  have hJ : HasDerivAt J noise (0 : ℝ) := by
    change HasDerivAt ((fun _ : ℝ => input)+fun θ => θ • noise) _ _
    simpa only [id_eq,one_smul,zero_add] using
      (hasDerivAt_const (0 : ℝ) input).add ((hasDerivAt_id (0 : ℝ)).smul_const noise)
  have hW : HasDerivAt w (2*u*k*V) (0 : ℝ) := by
    have h := (hU.mul hU).mul (hasDerivAt_const (0 : ℝ) V)
    change HasDerivAt ((u₁*u₁)*(fun _ => V)) _ _
    convert h using 1
    ext s
    have htwo : (2 : E) s = 2 := rfl
    have hu₀ : u₁ (0 : ℝ) = u := by simp [u₁]
    simp only [hu₀,ContinuousMap.mul_apply,ContinuousMap.add_apply,htwo,mul_zero,add_zero]
    ring
  have hD : HasDerivAt D (op k) (0 : ℝ) := op.hasFDerivAt.comp_hasDerivAt 0 hU
  have hop (v : E) (s : Icc (0 : ℝ) T) : op v s = loading v s := by
    change (Real.sqrt A)⁻¹*(∫ r in (0 : ℝ)..s.val,q (cl r)*v (cl r)) = _
    rw [show (∫ r in (0 : ℝ)..s.val,q (cl r)*v (cl r)) =
      ∫ r in (0 : ℝ)..s.val,v (cl r)*q (cl r) from intervalIntegral.integral_congr (fun r _ => mul_comm _ _)]
    dsimp only [loading]
    rw [mul_comm,div_eq_mul_inv]
  have hEq' (θ g : ℝ) (s : Icc (0 : ℝ) T) :
      X (θ,g) s = J θ s+g*D θ s-∫ r in (0 : ℝ)..s.val,w θ (cl r)*a (X (θ,g) (cl r)) := by
    change X (θ,g) s = J θ s+g*op (u₁ θ) s-_
    rw [hop]
    simpa only [J,w,u₁,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.mul_apply,pow_two] using hEq θ g s
  have hXY := lamperti_height_reserve_mixed_derivative_eq hT J D w X ha ha' ha'' hDa hDa' hX 0 g hW hD
    hEq' t
  have hU₀ : u₁ (0 : ℝ) = u := by simp [u₁]
  have hY : Y t = loading k t-
      ∫ r in (0 : ℝ)..t.val,
        let s := cl r
        (u s)^2*V s*a' (X (0,g) s)*Y s+
          V s*(2*u s*k s*a' (X (0,g) s)*G 0 s+(u s)^2*a'' (X (0,g) s)*P s*G 0 s) := by
    rw [hXY,hop]
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    have htwo (s : Icc (0 : ℝ) T) : (2 : E) s = 2 := rfl
    dsimp only [cl,G,Y,P]
    simp only [w,hU₀,ContinuousMap.mul_apply,htwo]
    ring
  refine ⟨?_,hY⟩
  have hXD : Differentiable ℝ (fun θ : ℝ => X (θ,g)) :=
    (hX.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const g))
  have hXP : HasDerivAt (fun θ : ℝ => X (θ,g)) P 0 := (hXD 0).hasDerivAt
  let J₁ := fun θ => J θ+g • D θ
  have hJ₁ : HasDerivAt J₁ (noise+g • op k) (0 : ℝ) := by
    change HasDerivAt (J+g • D) _ _
    exact hJ.add (hD.const_smul g)
  have hEq₁ (θ : ℝ) (s : Icc (0 : ℝ) T) :
      X (θ,g) s = J₁ θ s-∫ r in (0 : ℝ)..s.val,w θ (cl r)*a (X (θ,g) (cl r)) := hEq' θ g s
  have h := lamperti_path_derivative_eq hT ha ha' hDa hJ₁ hW hXP (Eventually.of_forall hEq₁) t
  have hi : (noise+g • op k) t = noise t+g*loading k t := by
    change noise t+g*op k t = noise t+g*loading k t
    rw [hop]
  rw [h,hi]
  have htwo (s : Icc (0 : ℝ) T) : (2 : E) s = 2 := rfl
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [cl]
  simp only [w,hU₀,ContinuousMap.mul_apply,htwo]
  ring

end DufetelleMath.MathematicalFinance
