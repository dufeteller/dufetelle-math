/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiSmoothFlow
import DufetelleMath.MathematicalFinance.VarianceClockReservedGaussianSmooth
import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores
import DufetelleMath.MathematicalFinance.VarianceClockTerminalJetTransfer

/-! Linear height responses and first Gaussian scores on a fixed base path. -/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace DufetelleMath.MathematicalFinance

/-- With the base path and reserve held fixed, the height response and
its Gaussian derivative depend linearly on the height direction and its
actual additive shock. Both use the inverse of the same Volterra block. -/
theorem exists_linear_varianceClock_cell_height_response
    {T : ℝ} (hT : 0 ≤ T) (A B C D : C(Icc (0 : ℝ) T,ℝ))
    (load : C(Icc (0 : ℝ) T,ℝ) →L[ℝ] C(Icc (0 : ℝ) T,ℝ)) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let E := C(I,ℝ)
    ∃ P Y : E × E →L[ℝ] E,
      ∀ k J p y : E,
      (∀ s : I, p s = J s-∫ r in (0 : ℝ)..s.val,A (cl r)*p (cl r)+B (cl r)*k (cl r)) →
      (∀ s : I, y s = load k s-∫ r in (0 : ℝ)..s.val,
        A (cl r)*y (cl r)+C (cl r)*k (cl r)+D (cl r)*p (cl r)) →
      p = P (k,J) ∧ y = Y (k,J) := by
  intro I cl E
  let prim := timePrimitiveContinuousMap hT
  let L := ContinuousLinearMap.id ℝ E+prim ∘L ContinuousLinearMap.mul ℝ E A
  obtain ⟨inv,hinv⟩ := isInvertible_timePrimitive_perturbation hT A
  change inv.toContinuousLinearMap = L at hinv
  let fst := ContinuousLinearMap.fst ℝ E E
  let snd := ContinuousLinearMap.snd ℝ E E
  let P := inv.symm.toContinuousLinearMap ∘L (snd-prim ∘L ContinuousLinearMap.mul ℝ E B ∘L fst)
  let Y := inv.symm.toContinuousLinearMap ∘L (load ∘L fst-prim ∘L
    (ContinuousLinearMap.mul ℝ E C ∘L fst+ContinuousLinearMap.mul ℝ E D ∘L P))
  refine ⟨P,Y,fun k J p y hp hy => ?_⟩
  have hb : L p = J-prim (B*k) := by
    ext s
    change p s+(∫ r in (0 : ℝ)..s.val,A (cl r)*p (cl r)) = J s-(∫ r in (0 : ℝ)..s.val,B (cl r)*k (cl r))
    have he := intervalIntegral.integral_add (μ := volume)
      (f := fun r => A (cl r)*p (cl r)) (g := fun r => B (cl r)*k (cl r))
      (((A.continuous.comp continuous_projIcc).mul (p.continuous.comp continuous_projIcc)).intervalIntegrable 0 s.val)
      (((B.continuous.comp continuous_projIcc).mul (k.continuous.comp continuous_projIcc)).intervalIntegrable 0 s.val)
    have hh := hp s
    rw [he] at hh
    linarith only [hh]
  have hp' : p = P (k,J) := by
    have he := congrArg (fun X : E => inv.symm X) hb
    rw [← hinv,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at he
    exact he
  have hy' : L y = load k-prim (C*k+D*p) := by
    ext s
    change y s+(∫ r in (0 : ℝ)..s.val,A (cl r)*y (cl r)) = load k s-
      (∫ r in (0 : ℝ)..s.val,C (cl r)*k (cl r)+D (cl r)*p (cl r))
    let a₀ := fun r => A (cl r)*y (cl r)
    let b₀ := fun r => C (cl r)*k (cl r)+D (cl r)*p (cl r)
    have ha₀ : Continuous a₀ := (A.continuous.comp continuous_projIcc).mul (y.continuous.comp continuous_projIcc)
    have hb₀ : Continuous b₀ := ((C.continuous.comp continuous_projIcc).mul
      (k.continuous.comp continuous_projIcc)).add ((D.continuous.comp continuous_projIcc).mul
        (p.continuous.comp continuous_projIcc))
    have hh := hy s
    have hEq : (fun r => a₀ r+b₀ r) = fun r =>
        A (cl r)*y (cl r)+C (cl r)*k (cl r)+D (cl r)*p (cl r) := funext (fun r => by dsimp only [a₀,b₀]; ring)
    rw [← hEq,intervalIntegral.integral_add (ha₀.intervalIntegrable 0 s.val) (hb₀.intervalIntegrable 0 s.val)] at hh
    exact add_eq_of_eq_sub (by simpa only [sub_sub,a₀,b₀,add_comm] using hh)
  refine ⟨hp',?_⟩
  have he := congrArg (fun X : E => inv.symm X) hy'
  rw [← hinv,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,hp'] at he
  exact he

/-- Directions with the same base reserved path have a first relative
Gaussian score that is linear in the height and noise directions.
Thus different affine presentations of the direction give the same score. -/
theorem exists_linear_varianceClock_affine_first_score
    {T : ℝ} (hT : 0 ≤ T) (u q V input : C(Icc (0 : ℝ) T,ℝ))
    (X₀ : ℝ → C(Icc (0 : ℝ) T,ℝ)) {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (g : ℝ) (t : Icc (0 : ℝ) T) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let E := C(I,ℝ)
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    let loading := fun (v : E) (s : I) =>
      (∫ r in (0 : ℝ)..s.val,v (cl r)*q (cl r))/Real.sqrt A
    let j := deriv X₀ g t
    let j₁ := deriv (deriv X₀) g t
    ∃ score : E × E →L[ℝ] ℝ, ∀ (k noise : E) (X : ℝ × ℝ → E),
      ContDiff ℝ 2 X → (∀ z, X (0,z) = X₀ z) →
      (∀ θ z s, X (θ,z) s = input s+θ*noise s+z*loading (u+θ • k) s-
        ∫ r in (0 : ℝ)..s.val,((u+θ • k) (cl r))^2*V (cl r)*a (X (θ,z) (cl r))) →
      let P := deriv (fun θ => X (θ,g)) 0
      let G := fun θ => fderiv ℝ X (θ,g) ((0 : ℝ),1)
      let Y := deriv G 0
      score (k,noise) = gaussianIntegrationByPartsWeight g (P t*j⁻¹)
        (Y t*j⁻¹-P t*j₁*(j⁻¹)^2) := by
  intro I cl E A loading j j₁
  let G₀ := deriv X₀ g
  have ha₁ : ContDiff ℝ 1 (deriv a) := (show ContDiff ℝ (1+1) a from ha).deriv'
  have hDa (x : ℝ) : HasDerivAt a (deriv a x) x := ((ha.differentiable (by norm_num)) x).hasDerivAt
  have hDa₁ (x : ℝ) : HasDerivAt (deriv a) (deriv (deriv a) x) x :=
    ((ha₁.differentiable (by norm_num)) x).hasDerivAt
  let a₀ : E := ⟨fun s => a (X₀ g s),ha.continuous.comp (X₀ g).continuous⟩
  let a₁ : E := ⟨fun s => deriv a (X₀ g s),ha₁.continuous.comp (X₀ g).continuous⟩
  let a₂ : E := ⟨fun s => deriv (deriv a) (X₀ g s),(ha₁.continuous_deriv le_rfl).comp (X₀ g).continuous⟩
  let w := u^2*V
  let A₀ := w*a₁
  let B₀ := 2*u*V*a₀
  let C₀ := 2*u*V*a₁*G₀
  let D₀ := w*a₂*G₀
  let load : E →L[ℝ] E := (Real.sqrt A)⁻¹ •
    (timePrimitiveContinuousMap hT ∘L ContinuousLinearMap.mul ℝ E q)
  have hLoad (v : E) (s : I) : load v s = loading v s := by
    change (Real.sqrt A)⁻¹*(∫ r in (0 : ℝ)..s.val,q (cl r)*v (cl r)) = _
    rw [show (∫ r in (0 : ℝ)..s.val,q (cl r)*v (cl r)) =
      ∫ r in (0 : ℝ)..s.val,v (cl r)*q (cl r) from intervalIntegral.integral_congr (fun r _ => mul_comm _ _)]
    dsimp only [loading]
    rw [div_eq_mul_inv,mul_comm]
  obtain ⟨pMap,yMap,hPY⟩ := exists_linear_varianceClock_cell_height_response hT A₀ B₀ C₀ D₀ load
  let fst := ContinuousLinearMap.fst ℝ E E
  let snd := ContinuousLinearMap.snd ℝ E E
  let inMap := fst.prod (snd+g • (load ∘L fst))
  let atT : E →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  let ℘ := atT ∘L pMap ∘L inMap
  let Ψ := atT ∘L yMap ∘L inMap
  let score := (g*j⁻¹+j₁*(j⁻¹)^2) • ℘-j⁻¹ • Ψ
  refine ⟨score,fun k noise X hX hBase hEq => ?_⟩
  intro P G Y
  have hG : G 0 = G₀ := by
    have hEmb : HasDerivAt (fun z : ℝ => ((0 : ℝ),z)) ((0 : ℝ),1) g :=
      (hasDerivAt_const g (0 : ℝ)).prodMk (hasDerivAt_id g)
    have hh := ((hX.differentiable (by norm_num) (0,g)).hasFDerivAt.comp_hasDerivAt g hEmb).deriv
    change deriv (fun z => X (0,z)) g = G 0 at hh
    rw [funext hBase] at hh
    exact hh.symm
  have hJets := varianceClock_affine_height_jet_equations hT u k q V input noise X
    ha.continuous ha₁.continuous (ha₁.continuous_deriv le_rfl) hDa hDa₁ hX hEq g
  have hP (s : I) : P s = (noise+g • load k) s-
      ∫ r in (0 : ℝ)..s.val,A₀ (cl r)*P (cl r)+B₀ (cl r)*k (cl r) := by
    have h := (hJets s).1
    change P s = noise s+g*loading k s-∫ r in (0 : ℝ)..s.val,
      (u (cl r))^2*V (cl r)*deriv a (X (0,g) (cl r))*P (cl r)+
        2*u (cl r)*k (cl r)*V (cl r)*a (X (0,g) (cl r)) at h
    rw [← hLoad,hBase] at h
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    simp only [A₀,B₀,w,a₀,a₁]
    change _ = (u (cl r))^2*V (cl r)*deriv a (X₀ g (cl r))*P (cl r)+
      2*u (cl r)*V (cl r)*a (X₀ g (cl r))*k (cl r)
    ring
  have hY (s : I) : Y s = load k s-
      ∫ r in (0 : ℝ)..s.val,A₀ (cl r)*Y (cl r)+C₀ (cl r)*k (cl r)+D₀ (cl r)*P (cl r) := by
    have h := (hJets s).2
    change Y s = loading k s-∫ r in (0 : ℝ)..s.val,
      (u (cl r))^2*V (cl r)*deriv a (X (0,g) (cl r))*Y (cl r)+
        V (cl r)*(2*u (cl r)*k (cl r)*deriv a (X (0,g) (cl r))*G 0 (cl r)+
          (u (cl r))^2*deriv (deriv a) (X (0,g) (cl r))*P (cl r)*G 0 (cl r)) at h
    rw [← hLoad,hBase,hG] at h
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    simp only [A₀,C₀,D₀,w,a₁,a₂,ContinuousMap.mul_apply]
    change _ = (u (cl r))^2*V (cl r)*deriv a (X₀ g (cl r))*Y (cl r)+
      2*u (cl r)*V (cl r)*deriv a (X₀ g (cl r))*G₀ (cl r)*k (cl r)+
      (u (cl r))^2*V (cl r)*deriv (deriv a) (X₀ g (cl r))*G₀ (cl r)*P (cl r)
    ring
  obtain ⟨hP',hY'⟩ := hPY k (noise+g • load k) P Y hP hY
  change (g*j⁻¹+j₁*(j⁻¹)^2)*pMap (k,noise+g • load k) t-
      j⁻¹*yMap (k,noise+g • load k) t = _
  rw [← hP',← hY']
  unfold gaussianIntegrationByPartsWeight
  ring

/-- The first terminal density score is a fixed continuous linear
function of the cell's height and residual noise directions when the
base height, state and reserve are fixed. Smooth extensions that agree
with the affine control locally give the same score. -/
theorem exists_linear_varianceClock_terminal_first_score
    {T : ℝ} (hT : 0 ≤ T) (u q V input : C(Icc (0 : ℝ) T,ℝ))
    (X₀ : ℝ → C(Icc (0 : ℝ) T,ℝ)) {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a)
    (hSign : ∀ x, 0 ≤ deriv a x) (hV : ∀ t, 0 ≤ V t)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B)
    (g : ℝ) (t : Icc (0 : ℝ) T) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let E := C(I,ℝ)
    let A := ∫ r in (0 : ℝ)..T,q (cl r)
    let load := fun (v : E) (s : I) =>
      (∫ r in (0 : ℝ)..s.val,v (cl r)*q (cl r))/Real.sqrt A
    (∀ z s, X₀ z s = input s+z*load u s-
      ∫ r in (0 : ℝ)..s.val,(u (cl r))^2*V (cl r)*a (X₀ z (cl r))) →
    ∃ score : E × E →L[ℝ] ℝ,
      ∀ (k noise : E) (X : ℝ × ℝ → E) (F J : ℝ → ℝ → ℝ) (χ : ℝ → ℝ),
      ContDiff ℝ 3 X → (χ =ᶠ[𝓝 (0 : ℝ)] id) →
      (∀ θ z s, X (θ,z) s = input s+χ θ*noise s+z*load (u+χ θ • k) s-
        ∫ r in (0 : ℝ)..s.val,((u+χ θ • k) (cl r))^2*V (cl r)*a (X (θ,z) (cl r))) →
      (∀ θ z, F θ z = X (θ,z) t) → (∀ θ z, HasDerivAt (F θ) (J θ z) z) →
      let f := fun z : ℝ × ℝ => F z.1 z.2
      let jac := fun z : ℝ × ℝ => J z.1 z.2
      let p := ((0 : ℝ),g)
      let P := fderiv ℝ f p ((1 : ℝ),0)
      let J₀ := jac p
      let P₁ := fderiv ℝ jac p ((1 : ℝ),0)
      let J₁ := fderiv ℝ jac p ((0 : ℝ),1)
      score (k,noise) = gaussianIntegrationByPartsWeight g (P*J₀⁻¹)
        (P₁*J₀⁻¹-P*J₁*(J₀⁻¹)^2) := by
  intro I cl E A load hBase
  obtain ⟨score,hScore⟩ := exists_linear_varianceClock_affine_first_score hT u q V input X₀
    (ha.of_le (by norm_num)) g t
  refine ⟨score,fun k noise X F J χ hXC hχ hEq hF hJ => ?_⟩
  intro f jac p P J₀ P₁ J₁
  obtain ⟨Y,hYC,hYE,hLocal⟩ := exists_affine_reserved_flow_locally_eq hT u k q V input noise X χ 0
    hχ hV ha hSign hL hB hLip hBound hEq
  have hYE' (s z : ℝ) (r : I) : Y (s,z) r = input r+s*noise r+z*load (u+s • k) r-
      ∫ v in (0 : ℝ)..r.val,((u+s • k) (cl v))^2*V (cl v)*a (Y (s,z) (cl v)) := by
    simpa only [zero_smul,add_zero] using hYE s z r
  have hEqBase (z : ℝ) : Y (0,z) = X₀ z := by
    let G : E := (Real.sqrt A)⁻¹ • timePrimitiveContinuousMap hT (q*u)
    have hG (r : I) : G r = load u r := by
      change (Real.sqrt A)⁻¹*(∫ s in (0 : ℝ)..r.val,q (cl s)*u (cl s)) = _
      rw [show (∫ s in (0 : ℝ)..r.val,q (cl s)*u (cl s)) =
        ∫ s in (0 : ℝ)..r.val,u (cl s)*q (cl s) from intervalIntegral.integral_congr (fun s _ => mul_comm _ _)]
      simp only [load,div_eq_mul_inv,mul_comm]
    apply eq_dissipative_lamperti_paths hT (input+z • G) (u^2*V) _ _
      (fun x => ((ha.differentiable (by norm_num)) x).hasDerivAt)
      (ha.continuous_deriv (by norm_num)) hSign (fun r => mul_nonneg (sq_nonneg _) (hV r))
    · intro r
      change Y (0,z) r = input r+z*G r-
        ∫ s in (0 : ℝ)..r.val,(u (cl s))^2*V (cl s)*a (Y (0,z) (cl s))
      have h := hYE' 0 z r
      simpa only [zero_smul,zero_mul,add_zero,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,hG] using h
    · intro r
      change X₀ z r = input r+z*G r-
        ∫ s in (0 : ℝ)..r.val,(u (cl s))^2*V (cl s)*a (X₀ z (cl s))
      simpa only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,hG] using hBase z r
  have he : X =ᶠ[𝓝 p] Y := by simpa only [zero_add] using hLocal g
  have hDiff (v : ℝ × ℝ) : ContDiff ℝ 2 (fun z => fderiv ℝ Y z v) :=
    (hYC.contDiff_fderiv_apply (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  let Dh := fun (H : ℝ × ℝ → E) z => fderiv ℝ H z ((1 : ℝ),0)
  let Dg := fun (H : ℝ × ℝ → E) z => fderiv ℝ H z ((0 : ℝ),1)
  obtain ⟨hP,hJ₀,hP₁,_,hJ₁,_,_,_⟩ :=
    gaussian_terminal_score_jets_eq_path_evaluations X F J hXC t hF hJ 0 g
  have h₁ v : fderiv ℝ X p v = fderiv ℝ Y p v := congrArg (fun M : (ℝ × ℝ) →L[ℝ] E => M v) he.fderiv_eq
  have h₂ v w : fderiv ℝ (fun z => fderiv ℝ X z v) p w =
      fderiv ℝ (fun z => fderiv ℝ Y z v) p w := by
    have h : (fun z => fderiv ℝ X z v) =ᶠ[𝓝 p] (fun z => fderiv ℝ Y z v) :=
      he.fderiv.mono (fun z hz => congrArg (fun M : (ℝ × ℝ) →L[ℝ] E => M v) hz)
    exact congrArg (fun M : (ℝ × ℝ) →L[ℝ] E => M w) h.fderiv_eq
  have hSliceDg (H : ℝ × ℝ → E) (hD : Differentiable ℝ H) (z : ℝ) :
      deriv (fun r : ℝ => H (0,r)) z = Dg H (0,z) := by
    have hLine : HasDerivAt (fun s : ℝ => ((0 : ℝ),s)) ((0 : ℝ),1) z :=
      (hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z)
    exact ((hD (0,z)).hasFDerivAt.comp_hasDerivAt z hLine).deriv
  have hSliceDh (H : ℝ × ℝ → E) (hD : Differentiable ℝ H) :
      deriv (fun θ : ℝ => H (θ,g)) 0 = Dh H p := by
    have hLine : HasDerivAt (fun s : ℝ => (s,g)) ((1 : ℝ),0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 g)
    exact ((hD p).hasFDerivAt.comp_hasDerivAt 0 hLine).deriv
  have hFirst : deriv X₀ = fun z => Dg Y (0,z) := by
    rw [← funext hEqBase]
    exact funext (hSliceDg Y (hYC.differentiable (by norm_num)))
  have hSecond : deriv (deriv X₀) g = Dg (Dg Y) p := by
    rw [hFirst]
    exact hSliceDg _ ((hDiff (0,1)).differentiable (by norm_num)) g
  have hResp := hScore k noise Y (hYC.of_le (by norm_num)) hEqBase hYE'
  change score (k,noise) = gaussianIntegrationByPartsWeight g
    (deriv (fun θ : ℝ => Y (θ,g)) 0 t*(deriv X₀ g t)⁻¹)
    (deriv (fun θ : ℝ => Dg Y (θ,g)) 0 t*(deriv X₀ g t)⁻¹-
      deriv (fun θ : ℝ => Y (θ,g)) 0 t*deriv (deriv X₀) g t*((deriv X₀ g t)⁻¹)^2) at hResp
  change P = fderiv ℝ X p ((1 : ℝ),0) t at hP
  change J₀ = fderiv ℝ X p ((0 : ℝ),1) t at hJ₀
  change P₁ = fderiv ℝ (fun z => fderiv ℝ X z ((0 : ℝ),1)) p ((1 : ℝ),0) t at hP₁
  change J₁ = fderiv ℝ (fun z => fderiv ℝ X z ((0 : ℝ),1)) p ((0 : ℝ),1) t at hJ₁
  rw [hP,hJ₀,hP₁,hJ₁,h₁,h₁,h₂,h₂]
  rw [hSecond,hFirst,hSliceDh Y (hYC.differentiable (by norm_num)),
    hSliceDh (Dg Y) ((hDiff (0,1)).differentiable (by norm_num))] at hResp
  exact hResp

/-- A finite Gaussian fixing grid has a first score respecting each
linear combination for which the height and residual noise directions
combine linearly. The base path, factor and reserve of each cell are
held fixed in the comparison. -/
theorem ae_varianceClock_grid_first_score_linear_combination
    {Ω K ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (T : ι → ℝ) (hT : ∀ i, 0 ≤ T i)
    (u q V input : (i : ι) → Ω → C(Icc (0 : ℝ) (T i),ℝ))
    (X₀ : (i : ι) → Ω → ℝ → C(Icc (0 : ℝ) (T i),ℝ))
    (g : ι → Ω → ℝ) (k noise : (i : ι) → K → Ω → C(Icc (0 : ℝ) (T i),ℝ))
    (F J : ι → K → Ω → ℝ → ℝ → ℝ) (χ : K → ℝ → ℝ)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a)
    (hSign : ∀ x, 0 ≤ deriv a x) (hV : ∀ i w t, 0 ≤ V i w t)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B)
    (e₁ e₂ e : K) (c₁ c₂ : ℝ) (hχ : ∀ e, χ e =ᶠ[𝓝 (0 : ℝ)] id)
    (hJ : ∀ i e w θ z, HasDerivAt (F i e w θ) (J i e w θ z) z) :
    let I := fun i => Icc (0 : ℝ) (T i)
    let cl := fun i => projIcc 0 (T i) (hT i)
    let tT := fun i => (⟨T i,hT i,le_rfl⟩ : I i)
    let A := fun i w => ∫ r in (0 : ℝ)..T i,q i w (cl i r)
    let load := fun i w (v : C(I i,ℝ)) (s : I i) =>
      (∫ r in (0 : ℝ)..s.val,v (cl i r)*q i w (cl i r))/Real.sqrt (A i w)
    (∀ᵐ w ∂μ, ∀ i z s, X₀ i w z s = input i w s+z*load i w (u i w) s-
      ∫ r in (0 : ℝ)..s.val,(u i w (cl i r))^2*V i w (cl i r)*a (X₀ i w z (cl i r))) →
    (∀ e, ∀ᵐ w ∂μ, ∀ i, ∃ X : ℝ × ℝ → C(I i,ℝ), ContDiff ℝ 3 X ∧
      (∀ θ z s, X (θ,z) s = input i w s+χ e θ*noise i e w s+z*load i w (u i w+χ e θ • k i e w) s-
        ∫ r in (0 : ℝ)..s.val,((u i w+χ e θ • k i e w) (cl i r))^2*V i w (cl i r)*a (X (θ,z) (cl i r))) ∧
      ∀ θ z, F i e w θ z = X (θ,z) (tT i)) →
    (∀ᵐ w ∂μ, ∀ i, k i e w = c₁ • k i e₁ w+c₂ • k i e₂ w ∧
      noise i e w = c₁ • noise i e₁ w+c₂ • noise i e₂ w) →
    let score := fun e w => ∑ i,
      let f := fun z : ℝ × ℝ => F i e w z.1 z.2
      let jac := fun z : ℝ × ℝ => J i e w z.1 z.2
      let p := ((0 : ℝ),g i w)
      let P := fderiv ℝ f p ((1 : ℝ),0)
      let J₀ := jac p
      let P₁ := fderiv ℝ jac p ((1 : ℝ),0)
      let J₁ := fderiv ℝ jac p ((0 : ℝ),1)
      gaussianIntegrationByPartsWeight (g i w) (P*J₀⁻¹)
        (P₁*J₀⁻¹-P*J₁*(J₀⁻¹)^2)
    ∀ᵐ w ∂μ, score e w = c₁*score e₁ w+c₂*score e₂ w := by
  intro I cl tT A load hBase hPath hComb score
  filter_upwards [hBase,hPath e,hPath e₁,hPath e₂,hComb] with w hw hp hp₁ hp₂ hc
  let cell := fun i e =>
    let f := fun z : ℝ × ℝ => F i e w z.1 z.2
    let j := fun z : ℝ × ℝ => J i e w z.1 z.2
    let p := ((0 : ℝ),g i w)
    let P := fderiv ℝ f p ((1 : ℝ),0)
    let P₁ := fderiv ℝ j p ((1 : ℝ),0)
    let J₁ := fderiv ℝ j p ((0 : ℝ),1)
    let Jinv := (j p)⁻¹
    gaussianIntegrationByPartsWeight (g i w) (P*Jinv) (P₁*Jinv-P*J₁*Jinv^2)
  have hCell i : cell i e = c₁*cell i e₁+c₂*cell i e₂ := by
    obtain ⟨σ,hσ⟩ := exists_linear_varianceClock_terminal_first_score (hT i) (u i w) (q i w)
      (V i w) (input i w) (X₀ i w) ha hSign (hV i w) hL hB hLip hBound (g i w) (tT i) (hw i)
    have hMatch (e : K) (he : ∃ X : ℝ × ℝ → C(I i,ℝ), ContDiff ℝ 3 X ∧
        (∀ θ z s, X (θ,z) s = input i w s+χ e θ*noise i e w s+z*load i w (u i w+χ e θ • k i e w) s-
          ∫ r in (0 : ℝ)..s.val,((u i w+χ e θ • k i e w) (cl i r))^2*V i w (cl i r)*a (X (θ,z) (cl i r))) ∧
        ∀ θ z, F i e w θ z = X (θ,z) (tT i)) : σ (k i e w,noise i e w) = cell i e := by
      obtain ⟨X,hX,hEq,hF⟩ := he
      exact hσ (k i e w) (noise i e w) X (F i e w) (J i e w) (χ e) hX (hχ e) hEq hF (hJ i e w)
    rw [← hMatch e (hp i),← hMatch e₁ (hp₁ i),← hMatch e₂ (hp₂ i),(hc i).1,(hc i).2]
    change σ (c₁ • (k i e₁ w,noise i e₁ w)+c₂ • (k i e₂ w,noise i e₂ w)) = _
    simp only [map_add,map_smul,smul_eq_mul]
  change (∑ i,cell i e) = c₁*(∑ i,cell i e₁)+c₂*(∑ i,cell i e₂)
  simp_rw [hCell]
  simp only [Finset.sum_add_distrib,Finset.mul_sum]

end DufetelleMath.MathematicalFinance
