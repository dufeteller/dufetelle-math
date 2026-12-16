import DufetelleMath.MathematicalFinance.DissipativeLampertiSmoothFlow
import DufetelleMath.MathematicalFinance.VarianceClockReservedGaussianSmooth
import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores

/-! Linear height responses and first Gaussian scores on a fixed base path. -/

open MeasureTheory Set
open scoped ContDiff Interval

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

end DufetelleMath.MathematicalFinance
