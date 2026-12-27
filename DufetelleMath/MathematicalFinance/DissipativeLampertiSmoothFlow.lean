/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ContinuousPathComposition
import DufetelleMath.MathematicalFinance.VarianceClockHeightVariation
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Smooth dependence and differentiated equations for continuous Lamperti flows. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The linearization in the path variable of a scalar Volterra equation
is invertible for any continuous damping coefficient. -/
theorem isInvertible_timePrimitive_perturbation
    {T : ℝ} (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T,ℝ)) :
    let P := C(Icc (0 : ℝ) T,ℝ)
    (ContinuousLinearMap.id ℝ P + timePrimitiveContinuousMap hT ∘L
      ContinuousLinearMap.mul ℝ P A).IsInvertible := by
  intro P
  let cl := projIcc 0 T hT
  let L : P →L[ℝ] P := ContinuousLinearMap.id ℝ P + timePrimitiveContinuousMap hT ∘L
    ContinuousLinearMap.mul ℝ P A
  have hL (X : P) (t : Icc (0 : ℝ) T) :
      L X t = X t+(∫ r in (0 : ℝ)..t.val,A (cl r)*X (cl r)) := rfl
  let d := fun s z => -(A (cl s)*z)
  have hD : Continuous (Function.uncurry d) :=
    ((A.continuous.comp continuous_projIcc).comp continuous_fst |>.mul continuous_snd).neg
  have hLip (s : ℝ) (_ : s ∈ Icc 0 T) (x y : ℝ) : |d s x-d s y| ≤ ‖A‖*|x-y| := by
    rw [show d s x-d s y = -(A (cl s)*(x-y)) by dsimp only [d]; ring,abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_right (A.norm_coe_le_norm _) (abs_nonneg _)
  have hSolve (J : P) := existsUnique_continuous_lampertiIntegralFlow hT (norm_nonneg A) J d hD hLip
  have hEq (J X : P) : L X = J ↔
      ∀ t : Icc (0 : ℝ) T, X t = J t+(∫ r in (0 : ℝ)..t.val,d r (X (cl r))) := by
    constructor
    · intro h t
      have ht := congrArg (fun f : P => f t) h
      change L X t = J t at ht
      rw [hL] at ht
      change X t = J t+∫ r in (0 : ℝ)..t.val,-(A (cl r)*X (cl r))
      rw [intervalIntegral.integral_neg]
      linarith only [ht]
    · intro h
      ext t
      rw [hL]
      have ht := h t
      change X t = J t+∫ r in (0 : ℝ)..t.val,-(A (cl r)*X (cl r)) at ht
      rw [intervalIntegral.integral_neg] at ht
      linarith only [ht]
  have hinj : Function.Injective L := by
    intro X Y hXY
    obtain ⟨V,hV,hUni⟩ := hSolve (L Y)
    exact (hUni X ((hEq (L Y) X).mp hXY)).trans
      (hUni Y ((hEq (L Y) Y).mp rfl)).symm
  have hsurj : Function.Surjective L := by
    intro J
    obtain ⟨V,hV,_⟩ := hSolve J
    exact ⟨V,(hEq J V).mpr hV⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj),rfl⟩

/-- Smooth dependence of a continuous Lamperti path on external parameters.
The path, additive input and time weight may live on different spaces. -/
theorem contDiffAt_lampertiIntegralFlow_of_equation
    {T : ℝ} (hT : 0 ≤ T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J w X : E → C(Icc (0 : ℝ) T,ℝ)) (p : E)
    {n : ℕ} (hn : n ≠ 0) {a : ℝ → ℝ} (ha : ContDiff ℝ n a)
    (hJ : ContDiffAt ℝ n J p) (hw : ContDiffAt ℝ n w p) (hX : ContinuousAt X p)
    (hEq : ∀ᶠ v in 𝓝 p, ∀ t : Icc (0 : ℝ) T, X v t = J v t -
      ∫ r in (0 : ℝ)..t.val,w v (projIcc 0 T hT r)*a (X v (projIcc 0 T hT r))) :
    ContDiffAt ℝ n X p := by
  let P := C(Icc (0 : ℝ) T,ℝ)
  let prim := timePrimitiveContinuousMap hT
  let lift := scalarPathComposition (I := Icc (0 : ℝ) T) a ha.continuous
  let F := fun (z : E × P) => z.2 + prim (w z.1*lift z.2)-J z.1
  have hF : ContDiffAt ℝ n F (p,X p) := by
    have hL : ContDiffAt ℝ n (fun z : E × P => lift z.2) (p,X p) :=
      (contDiff_scalarPathComposition n ha).contDiffAt.comp _ contDiffAt_snd
    have hW : ContDiffAt ℝ n (fun z : E × P => w z.1) (p,X p) :=
      hw.comp _ contDiffAt_fst
    exact (contDiffAt_snd.add (prim.contDiff.contDiffAt.comp _ (hW.mul hL))).sub
      (hJ.comp _ contDiffAt_fst)
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hOne : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hA' : Continuous (deriv a) := ha.continuous_deriv hOne
  have hDer := hasFDerivAt_scalarPathComposition ha.continuous hA'
    (fun s => ((ha.differentiable hn') s).hasDerivAt) (X p)
  let A := w p*scalarPathComposition (deriv a) hA' (X p)
  let L : P →L[ℝ] P := ContinuousLinearMap.id ℝ P + prim ∘L ContinuousLinearMap.mul ℝ P A
  let LeftMul : P →L[ℝ] P := ContinuousLinearMap.mul ℝ P (w p)
  have hMul : LeftMul ∘L ContinuousLinearMap.mul ℝ P
      (scalarPathComposition (deriv a) hA' (X p)) = ContinuousLinearMap.mul ℝ P A := by
    ext y t
    change w p t*(deriv a (X p t)*y t) = (w p t*deriv a (X p t))*y t
    ring
  have hPartial : HasFDerivAt (fun x : P => F (p,x)) L (X p) := by
    have hMid := prim.hasFDerivAt.comp (X p) (LeftMul.hasFDerivAt.comp (X p) hDer)
    have h := ((hasFDerivAt_id (X p)).add hMid).sub_const (J p)
    rw [hMul] at h
    exact h
  have hSlice : HasFDerivAt (fun x : P => (p,x)) (.inr ℝ E P) (X p) := by
    have hMap : (0 : P →L[ℝ] E).prod (ContinuousLinearMap.id ℝ P) = .inr ℝ E P := by
      ext x <;> rfl
    exact hMap ▸ (hasFDerivAt_const p (x := X p)).prodMk (hasFDerivAt_id (X p))
  have hEqDer := ((hF.differentiableAt hn').hasFDerivAt.comp (X p) hSlice).fderiv
  change fderiv ℝ (fun x : P => F (p,x)) (X p) = _ at hEqDer
  rw [hPartial.fderiv] at hEqDer
  have hInv : (fderiv ℝ F (p,X p) ∘L .inr ℝ E P).IsInvertible := by
    rw [← hEqDer]
    exact isInvertible_timePrimitive_perturbation hT A
  have hEq' : ∀ᶠ v in 𝓝 p, F (v,X v) = 0 := by
    filter_upwards [hEq] with v hv
    ext t
    change X v t+(∫ r in (0 : ℝ)..t.val,
      w v (projIcc 0 T hT r)*a (X v (projIcc 0 T hT r)))-J v t = 0
    linarith only [hv t]
  have hp : F (p,X p) = 0 := hEq'.self_of_nhds
  have hNear := (continuousAt_id.prodMk hX).eventually
    (hF.eventually_apply_eq_iff_implicitFunction hn' hInv)
  have hLocal : hF.implicitFunction hn' hInv =ᶠ[𝓝 p] X := by
    filter_upwards [hNear,hEq'] with v hv he
    exact hv.mp (he.trans hp.symm)
  exact (hF.contDiffAt_implicitFunction hn' hInv).congr_of_eventuallyEq hLocal.symm

/-- Differentiate a Lamperti equation along one parameter. The time
primitive acts on continuous paths, so differentiation commutes with it
in the uniform norm. -/
theorem lamperti_path_derivative_eq
    {T : ℝ} (hT : 0 ≤ T) {a a' : ℝ → ℝ} (ha : Continuous a) (ha' : Continuous a')
    (hDa : ∀ z, HasDerivAt a (a' z) z) {p : ℝ}
    {J w X : ℝ → C(Icc (0 : ℝ) T,ℝ)} {J' w' X' : C(Icc (0 : ℝ) T,ℝ)}
    (hJ : HasDerivAt J J' p) (hw : HasDerivAt w w' p) (hX : HasDerivAt X X' p) :
    let cl := projIcc 0 T hT
    (∀ᶠ v in 𝓝 p, ∀ t : Icc (0 : ℝ) T, X v t = J v t-
      ∫ r in (0 : ℝ)..t.val,w v (cl r)*a (X v (cl r))) →
    ∀ t : Icc (0 : ℝ) T, X' t = J' t-∫ r in (0 : ℝ)..t.val,
      w p (cl r)*a' (X p (cl r))*X' (cl r)+w' (cl r)*a (X p (cl r)) := by
  intro cl hEq t
  let prim := timePrimitiveContinuousMap hT
  let f := scalarPathComposition (I := Icc (0 : ℝ) T) a ha
  have hF := (hasFDerivAt_scalarPathComposition ha ha' hDa (X p)).comp_hasDerivAt p hX
  have hProd := hw.mul hF
  have hR := hJ.sub (prim.hasFDerivAt.comp_hasDerivAt p hProd)
  have hLoc : (fun v => J v-prim (w v*f (X v))) =ᶠ[𝓝 p] X := by
    filter_upwards [hEq] with v hv
    ext s
    exact (hv s).symm
  have he := congrArg (fun j : C(Icc (0 : ℝ) T,ℝ) => j t) (hX.unique (hR.congr_of_eventuallyEq hLoc.symm))
  change X' t = J' t-∫ r in (0 : ℝ)..t.val,
    w' (cl r)*a (X p (cl r))+w p (cl r)*(a' (X p (cl r))*X' (cl r)) at he
  rw [he]
  congr 1
  exact intervalIntegral.integral_congr (fun r _ => by ring)

/-- Differentiate a linear Volterra response whose damping and source
depend on the parameter. The new damping is the original damping. -/
theorem damped_path_derivative_eq
    {T : ℝ} (hT : 0 ≤ T) {p : ℝ}
    {J A b Y : ℝ → C(Icc (0 : ℝ) T,ℝ)} {J' A' b' Y' : C(Icc (0 : ℝ) T,ℝ)}
    (hJ : HasDerivAt J J' p) (hA : HasDerivAt A A' p)
    (hb : HasDerivAt b b' p) (hY : HasDerivAt Y Y' p) :
    let cl := projIcc 0 T hT
    (∀ᶠ v in 𝓝 p, ∀ t : Icc (0 : ℝ) T, Y v t = J v t-
      ∫ r in (0 : ℝ)..t.val,A v (cl r)*Y v (cl r)+b v (cl r)) →
    ∀ t : Icc (0 : ℝ) T, Y' t = J' t-∫ r in (0 : ℝ)..t.val,
      A p (cl r)*Y' (cl r)+A' (cl r)*Y p (cl r)+b' (cl r) := by
  intro cl hEq t
  let prim := timePrimitiveContinuousMap hT
  have h := hJ.sub (prim.hasFDerivAt.comp_hasDerivAt p ((hA.mul hY).add hb))
  have hLoc : (fun v => J v-prim (A v*Y v+b v)) =ᶠ[𝓝 p] Y := by
    filter_upwards [hEq] with v hv
    ext s
    exact (hv s).symm
  have he := congrArg (fun j : C(Icc (0 : ℝ) T,ℝ) => j t) (hY.unique (h.congr_of_eventuallyEq hLoc.symm))
  change Y' t = J' t-∫ r in (0 : ℝ)..t.val,
    A' (cl r)*Y p (cl r)+A p (cl r)*Y' (cl r)+b' (cl r) at he
  rw [he]
  congr 1
  exact intervalIntegral.integral_congr (fun r _ => by ring)

/-- Differentiate a Lamperti first response in a second parameter.
The mixed response has the same damping as the first response. -/
theorem lamperti_mixed_path_derivative_eq
    {T : ℝ} (hT : 0 ≤ T) {a a' a'' : ℝ → ℝ}
    (ha : Continuous a) (ha' : Continuous a') (ha'' : Continuous a'')
    (hDa : ∀ z, HasDerivAt a (a' z) z) (hDa' : ∀ z, HasDerivAt a' (a'' z) z) {p : ℝ}
    {J₁ w w₁ X Y : ℝ → C(Icc (0 : ℝ) T,ℝ)} {J₁' w' w₁' X' Y' : C(Icc (0 : ℝ) T,ℝ)}
    (hJ₁ : HasDerivAt J₁ J₁' p) (hw : HasDerivAt w w' p) (hw₁ : HasDerivAt w₁ w₁' p)
    (hX : HasDerivAt X X' p) (hY : HasDerivAt Y Y' p) :
    let cl := projIcc 0 T hT
    (∀ᶠ v in 𝓝 p, ∀ t : Icc (0 : ℝ) T, Y v t = J₁ v t-
      ∫ r in (0 : ℝ)..t.val,
        let s := cl r
        w v s*a' (X v s)*Y v s+w₁ v s*a (X v s)) →
    ∀ t : Icc (0 : ℝ) T, Y' t = J₁' t-
      ∫ r in (0 : ℝ)..t.val,
        let s := cl r
        w p s*a' (X p s)*Y' s+
        (w' s*a' (X p s)+w p s*a'' (X p s)*X' s)*Y p s+
        w₁' s*a (X p s)+w₁ p s*a' (X p s)*X' s := by
  intro cl hEq t
  have hA := hw.mul ((hasFDerivAt_scalarPathComposition ha' ha'' hDa' (X p)).comp_hasDerivAt p hX)
  have hb := hw₁.mul ((hasFDerivAt_scalarPathComposition ha ha' hDa (X p)).comp_hasDerivAt p hX)
  have he := damped_path_derivative_eq hT hJ₁ hA hb hY hEq t
  rw [he]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  let s := cl r
  change w p s*a' (X p s)*Y' s+
    (w' s*a' (X p s)+w p s*(a'' (X p s)*X' s))*Y p s+
      (w₁' s*a (X p s)+w₁ p s*(a' (X p s)*X' s)) = _
  ring

/-- The mixed height-reserve derivative is a dissipative response to
the derivative of the reserve loading and the two differentiated drift
terms. Its Gaussian and height coordinates are taken jointly. -/
theorem lamperti_height_reserve_mixed_derivative_eq
    {T : ℝ} (hT : 0 ≤ T)
    (J D w : ℝ → C(Icc (0 : ℝ) T,ℝ)) (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ))
    {a a' a'' : ℝ → ℝ} (ha : Continuous a) (ha' : Continuous a') (ha'' : Continuous a'')
    (hDa : ∀ z, HasDerivAt a (a' z) z) (hDa' : ∀ z, HasDerivAt a' (a'' z) z)
    (hX : ContDiff ℝ 2 X) (θ g : ℝ)
    {w' D' : C(Icc (0 : ℝ) T,ℝ)} (hw : HasDerivAt w w' θ) (hD : HasDerivAt D D' θ) :
    let cl := projIcc 0 T hT
    (∀ v z t, X (v,z) t = J v t+z*D v t-
      ∫ r in (0 : ℝ)..t.val,w v (cl r)*a (X (v,z) (cl r))) →
    let P := deriv (fun v => X (v,g)) θ
    let G := fun v => fderiv ℝ X (v,g) ((0 : ℝ),1)
    let Y := deriv G θ
    ∀ t : Icc (0 : ℝ) T, Y t = D' t-
      ∫ r in (0 : ℝ)..t.val,
        let s := cl r
        w θ s*a' (X (θ,g) s)*Y s+
          (w' s*a' (X (θ,g) s)+w θ s*a'' (X (θ,g) s)*P s)*G θ s := by
  intro cl hEq P G Y t
  let E := C(Icc (0 : ℝ) T,ℝ)
  have hV : HasDerivAt (fun v : ℝ => (v,g)) ((1 : ℝ),0) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ g)
  have hVar (v : ℝ) : HasDerivAt (fun z : ℝ => (v,z)) ((0 : ℝ),1) g :=
    (hasDerivAt_const g v).prodMk (hasDerivAt_id g)
  have hXd (p : ℝ × ℝ) := ((hX.differentiable (by norm_num)) p).hasFDerivAt
  have hPX : HasDerivAt (fun v => X (v,g)) P θ := by
    have h := (hXd (θ,g)).comp_hasDerivAt θ hV
    rw [show P = _ from h.deriv]
    exact h
  have hGX (v : ℝ) : HasDerivAt (fun z => X (v,z)) (G v) g :=
    (hXd (v,g)).comp_hasDerivAt g (hVar v)
  have hG : ContDiff ℝ 1 G := (hX.contDiff_fderiv_apply (by norm_num)).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
  have hY : HasDerivAt G Y θ := ((hG.differentiable (by norm_num)) θ).hasDerivAt
  have hZero : HasDerivAt (fun _ : ℝ => (0 : E)) (0 : E) θ := hasDerivAt_const θ 0
  have hEqG (v : ℝ) (t : Icc (0 : ℝ) T) :
      G v t = D v t-∫ r in (0 : ℝ)..t.val,w v (cl r)*a' (X (v,g) (cl r))*G v (cl r) := by
    let I := fun z : ℝ => J v+z • D v
    have hI : HasDerivAt I (D v) g := by
      change HasDerivAt ((fun _ : ℝ => J v)+fun z => z • D v) _ g
      simpa only [id_eq,one_smul,zero_add] using
        (hasDerivAt_const g (J v)).add ((hasDerivAt_id g).smul_const (D v))
    have h := lamperti_path_derivative_eq hT ha ha' hDa hI
      (hasDerivAt_const g (w v)) (hGX v) (Eventually.of_forall (hEq v)) t
    simpa only [ContinuousMap.zero_apply,zero_mul,add_zero] using h
  have hEq' : ∀ᶠ v in 𝓝 θ, ∀ t : Icc (0 : ℝ) T, G v t = D v t-
      ∫ r in (0 : ℝ)..t.val,w v (cl r)*a' (X (v,g) (cl r))*G v (cl r)+(0 : E) (cl r)*a (X (v,g) (cl r)) := by
    have he (s : Icc (0 : ℝ) T) : (0 : E) s = 0 := rfl
    exact Eventually.of_forall (fun v t => by simpa only [he,zero_mul,add_zero] using hEqG v t)
  have h := lamperti_mixed_path_derivative_eq hT ha ha' ha'' hDa hDa' hD hw hZero hPX hY hEq' t
  simpa only [ContinuousMap.zero_apply,zero_mul,add_zero] using h

/-- The first three spatial variations of a reserved Lamperti path solve
linear equations with the same damping. The higher forcing terms are
polynomials in the lower variations. -/
theorem lamperti_reserved_spatial_variation_eqs
    {T : ℝ} (hT : 0 ≤ T)
    (input drive w : C(Icc (0 : ℝ) T,ℝ)) (X : ℝ → C(Icc (0 : ℝ) T,ℝ))
    {a a' a'' a''' : ℝ → ℝ} (ha : Continuous a) (ha' : Continuous a')
    (ha'' : Continuous a'') (ha''' : Continuous a''')
    (hD : ∀ z, HasDerivAt a (a' z) z) (hD' : ∀ z, HasDerivAt a' (a'' z) z)
    (hD'' : ∀ z, HasDerivAt a'' (a''' z) z) (hX : ContDiff ℝ 3 X) :
    let cl := projIcc 0 T hT
    (∀ g t, X g t = input t+g*drive t-
      ∫ r in (0 : ℝ)..t.val,w (cl r)*a (X g (cl r))) →
    let P := deriv X
    let Q := deriv P
    let R := deriv Q
    ∀ g (t : Icc (0 : ℝ) T),
      P g t = drive t-∫ r in (0 : ℝ)..t.val,w (cl r)*a' (X g (cl r))*P g (cl r) ∧
      Q g t = -(∫ r in (0 : ℝ)..t.val,
        let s := cl r
        w s*a' (X g s)*Q g s+w s*a'' (X g s)*(P g s)^2) ∧
      R g t = -(∫ r in (0 : ℝ)..t.val,
        let s := cl r
        w s*a' (X g s)*R g s+w s*(a''' (X g s)*(P g s)^3+3*a'' (X g s)*P g s*Q g s)) := by
  intro cl hEq P Q R
  let E := C(Icc (0 : ℝ) T,ℝ)
  let J := fun g : ℝ => input+g • drive
  have hP : ContDiff ℝ 2 P := (show ContDiff ℝ (2+1) X from hX).deriv'
  have hQ : ContDiff ℝ 1 Q := (show ContDiff ℝ (1+1) P from hP).deriv'
  have hXd (g : ℝ) : HasDerivAt X (P g) g := ((hX.differentiable (by norm_num)) g).hasDerivAt
  have hPd (g : ℝ) : HasDerivAt P (Q g) g := ((hP.differentiable (by norm_num)) g).hasDerivAt
  have hQd (g : ℝ) : HasDerivAt Q (R g) g := ((hQ.differentiable (by norm_num)) g).hasDerivAt
  have hJ (g : ℝ) : HasDerivAt J drive g := by
    change HasDerivAt ((fun _ : ℝ => input)+fun s => s • drive) drive g
    simpa only [id_eq,one_smul,zero_add] using
      (hasDerivAt_const g input).add ((hasDerivAt_id g).smul_const drive)
  have hw (g : ℝ) : HasDerivAt (fun _ : ℝ => w) (0 : E) g := hasDerivAt_const g w
  have he₁ (g : ℝ) (t : Icc (0 : ℝ) T) :
      P g t = drive t-∫ r in (0 : ℝ)..t.val,w (cl r)*a' (X g (cl r))*P g (cl r) := by
    have he := lamperti_path_derivative_eq hT ha ha' hD (hJ g) (hw g) (hXd g)
      (Eventually.of_forall hEq) t
    simpa only [ContinuousMap.zero_apply,zero_mul,add_zero] using he
  have he₂ (g : ℝ) (t : Icc (0 : ℝ) T) :
      Q g t = -(∫ r in (0 : ℝ)..t.val,
        let s := cl r
        w s*a' (X g s)*Q g s+w s*a'' (X g s)*(P g s)^2) := by
    have hDrv : HasDerivAt (fun _ : ℝ => drive) (0 : E) g := hasDerivAt_const g drive
    have hZero : HasDerivAt (fun _ : ℝ => (0 : E)) (0 : E) g := hasDerivAt_const g 0
    have hP' : ∀ᶠ v in 𝓝 g, ∀ t : Icc (0 : ℝ) T, P v t = drive t-
        ∫ r in (0 : ℝ)..t.val,w (cl r)*a' (X v (cl r))*P v (cl r)+(0 : E) (cl r)*a (X v (cl r)) :=
      Eventually.of_forall (fun v t => by
        have hZeroEval (s : Icc (0 : ℝ) T) : (0 : E) s = 0 := rfl
        simpa only [hZeroEval,zero_mul,add_zero] using he₁ v t)
    have h := lamperti_mixed_path_derivative_eq hT ha ha' ha'' hD hD' hDrv (hw g)
      hZero (hXd g) (hPd g) hP' t
    simpa only [ContinuousMap.zero_apply,zero_mul,zero_add,add_zero,zero_sub,mul_pow, pow_two,mul_assoc] using h
  intro g t
  refine ⟨he₁ g t,he₂ g t,?_⟩
  let A := fun v : ℝ => w*scalarPathComposition a' ha' (X v)
  let B := fun v : ℝ => w*scalarPathComposition a'' ha'' (X v)*P v*P v
  have hA' := (hw g).mul ((hasFDerivAt_scalarPathComposition ha' ha'' hD' (X g)).comp_hasDerivAt g (hXd g))
  have hA'₀ : HasDerivAt A (w*scalarPathComposition a'' ha'' (X g)*P g) g := by
    change HasDerivAt ((fun _ : ℝ => w) * (scalarPathComposition a' ha' ∘ X)) _ g
    convert hA' using 1
    ext s
    change w s*a'' (X g s)*P g s = 0*a' (X g s)+w s*(a'' (X g s)*P g s)
    ring
  have hBC := (hw g).mul ((hasFDerivAt_scalarPathComposition ha'' ha''' hD'' (X g)).comp_hasDerivAt g (hXd g))
  have hB' := (hBC.mul (hPd g)).mul (hPd g)
  let B' := w*scalarPathComposition a''' ha''' (X g)*(P g)^3+
    2*w*scalarPathComposition a'' ha'' (X g)*P g*Q g
  have hB'₀ : HasDerivAt B B' g := by
    change HasDerivAt (((fun _ : ℝ => w) * (scalarPathComposition a'' ha'' ∘ X))*P*P) B' g
    convert hB' using 1
    ext s
    change w s*a''' (X g s)*(P g s)^3+2*w s*a'' (X g s)*P g s*Q g s =
      ((0*a'' (X g s)+w s*(a''' (X g s)*P g s))*P g s+w s*a'' (X g s)*Q g s)*P g s+
        w s*a'' (X g s)*P g s*Q g s
    ring
  have hEq' : ∀ᶠ v in 𝓝 g, ∀ t : Icc (0 : ℝ) T, Q v t = (0 : E) t-
      ∫ r in (0 : ℝ)..t.val,A v (cl r)*Q v (cl r)+B v (cl r) := by
    filter_upwards with v s
    rw [he₂,show (0 : E) s = 0 from rfl,zero_sub]
    apply congrArg (fun x : ℝ => -x)
    exact intervalIntegral.integral_congr (fun r _ => by
      change w (cl r)*a' (X v (cl r))*Q v (cl r)+w (cl r)*a'' (X v (cl r))*(P v (cl r))^2 =
        w (cl r)*a' (X v (cl r))*Q v (cl r)+w (cl r)*a'' (X v (cl r))*P v (cl r)*P v (cl r)
      ring)
  have h := damped_path_derivative_eq hT (hasDerivAt_const g (0 : E)) hA'₀ hB'₀ (hQd g) hEq' t
  rw [h]
  simp only [ContinuousMap.zero_apply,zero_sub]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  have hTwo (s : Icc (0 : ℝ) T) : (2 : E) s = 2 := rfl
  dsimp only [A,B',cl]
  simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.pow_apply,
    scalarPathComposition_apply,hTwo]
  ring

end DufetelleMath.MathematicalFinance
