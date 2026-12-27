/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiSmoothFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Higher variations of the dissipative Lamperti path equation. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The second derivative of a smooth Volterra response keeps the
original damping. The other sources are the second product rule. -/
theorem damped_path_second_derivative_eq
    {T : ℝ} (hT : 0 ≤ T) {J A b Y : ℝ → C(Icc (0 : ℝ) T,ℝ)}
    (hJ : ContDiff ℝ 2 J) (hA : ContDiff ℝ 2 A) (hb : ContDiff ℝ 2 b) (hY : ContDiff ℝ 2 Y) :
    let cl := projIcc 0 T hT
    (∀ v t, Y v t = J v t-
      ∫ r in (0 : ℝ)..t.val,A v (cl r)*Y v (cl r)+b v (cl r)) →
    ∀ v (t : Icc (0 : ℝ) T),
      deriv (deriv Y) v t = deriv (deriv J) v t-
        ∫ r in (0 : ℝ)..t.val,
          let s := cl r
          A v s*deriv (deriv Y) v s+2*deriv A v s*deriv Y v s+
            deriv (deriv A) v s*Y v s+deriv (deriv b) v s := by
  intro cl hEq v t
  have hd {F : ℝ → C(Icc (0 : ℝ) T,ℝ)} (hF : ContDiff ℝ 2 F) (x : ℝ) :
      HasDerivAt F (deriv F x) x := ((hF.differentiable (by norm_num)) x).hasDerivAt
  have hdd {F : ℝ → C(Icc (0 : ℝ) T,ℝ)} (hF : ContDiff ℝ 2 F) (x : ℝ) :
      HasDerivAt (deriv F) (deriv (deriv F) x) x :=
    (((show ContDiff ℝ (1+1) F from hF).deriv'.differentiable (by norm_num)) x).hasDerivAt
  let B := fun x => deriv A x*Y x+deriv b x
  have hB := ((hdd hA v).mul (hd hY v)).add (hdd hb v)
  change HasDerivAt B _ v at hB
  have hEq' : ∀ᶠ x in 𝓝 v, ∀ s : Icc (0 : ℝ) T, deriv Y x s = deriv J x s-
      ∫ r in (0 : ℝ)..s.val,A x (cl r)*deriv Y x (cl r)+B x (cl r) := by
    filter_upwards with x s
    rw [damped_path_derivative_eq hT (hd hJ x) (hd hA x) (hd hb x) (hd hY x)
      (Eventually.of_forall hEq) s]
    congr 1
    exact intervalIntegral.integral_congr (fun r _ => by
      simp only [B,ContinuousMap.add_apply,ContinuousMap.mul_apply]
      ring)
  rw [damped_path_derivative_eq hT (hdd hJ v) (hd hA v) hB (hdd hY v) hEq' t]
  congr 1
  exact intervalIntegral.integral_congr (fun r _ => by
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply]
    ring)


/-- Differentiate a weighted scalar composition in continuous-path
space. Evaluation yields the pointwise first and second product rules. -/
private theorem weightedPath_second_jet
    {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (w X : ℝ → C(I,ℝ)) {a : ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) (hX : ContDiff ℝ 2 X) (ha : ContDiff ℝ 2 a) :
    let P := deriv X
    let Q := deriv P
    let F := fun x => w x*scalarPathComposition a ha.continuous (X x)
    ContDiff ℝ 2 F ∧ ∀ x s,
      deriv F x s = deriv w x s*a (X x s)+w x s*deriv a (X x s)*P x s ∧
      deriv (deriv F) x s = deriv (deriv w) x s*a (X x s)+
        2*deriv w x s*deriv a (X x s)*P x s+
        w x s*(deriv (deriv a) (X x s)*(P x s)^2+deriv a (X x s)*Q x s) := by
  intro P Q F
  have ha₁ : ContDiff ℝ 1 (deriv a) := (show ContDiff ℝ (1+1) a from ha).deriv'
  have hW₁ : ContDiff ℝ 1 (deriv w) := (show ContDiff ℝ (1+1) w from hw).deriv'
  have hP₁ : ContDiff ℝ 1 P := (show ContDiff ℝ (1+1) X from hX).deriv'
  have hW (x : ℝ) : HasDerivAt w (deriv w x) x := ((hw.differentiable (by norm_num)) x).hasDerivAt
  have hW₂ (x : ℝ) : HasDerivAt (deriv w) (deriv (deriv w) x) x :=
    ((hW₁.differentiable (by norm_num)) x).hasDerivAt
  have hD (x : ℝ) : HasDerivAt X (P x) x := ((hX.differentiable (by norm_num)) x).hasDerivAt
  have hP (x : ℝ) : HasDerivAt P (Q x) x := ((hP₁.differentiable (by norm_num)) x).hasDerivAt
  let A := fun x => scalarPathComposition a ha.continuous (X x)
  let A₁ := fun x => scalarPathComposition (deriv a) ha₁.continuous (X x)
  let A₂ := fun x => scalarPathComposition (deriv (deriv a)) (ha₁.continuous_deriv le_rfl) (X x)
  have hA (x : ℝ) : HasDerivAt A (A₁ x*P x) x :=
    (hasFDerivAt_scalarPathComposition ha.continuous ha₁.continuous
      (fun s => ((ha.differentiable (by norm_num)) s).hasDerivAt) (X x)).comp_hasDerivAt x (hD x)
  have hA₁ (x : ℝ) : HasDerivAt A₁ (A₂ x*P x) x :=
    (hasFDerivAt_scalarPathComposition ha₁.continuous (ha₁.continuous_deriv le_rfl)
      (fun s => ((ha₁.differentiable (by norm_num)) s).hasDerivAt) (X x)).comp_hasDerivAt x (hD x)
  have hF (x : ℝ) : HasDerivAt F (deriv w x*A x+w x*(A₁ x*P x)) x := (hW x).mul (hA x)
  have hF₁ : deriv F = fun x => deriv w x*A x+w x*(A₁ x*P x) :=
    funext (fun x => (hF x).deriv)
  have hF₂ (x : ℝ) := ((hW₂ x).mul (hA x)).add ((hW x).mul ((hA₁ x).mul (hP x)))
  refine ⟨hw.mul ((contDiff_scalarPathComposition 2 ha).comp hX),fun x s => ⟨?_,?_⟩⟩
  · rw [hF₁]
    simp only [A,A₁,ContinuousMap.add_apply,ContinuousMap.mul_apply,scalarPathComposition_apply]
    ring
  · rw [hF₁]
    rw [show deriv (fun x => deriv w x*A x+w x*(A₁ x*P x)) x = _ from (hF₂ x).deriv]
    simp only [A,A₁,A₂,Pi.mul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,scalarPathComposition_apply]
    ring

/-- Two height derivatives of the reserve variation have the same
Lamperti damping as the original reserve variation. -/
theorem lamperti_height_height_reserve_derivative_eq
    {T : ℝ} (hT : 0 ≤ T)
    (J D w : ℝ → C(Icc (0 : ℝ) T,ℝ)) (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ))
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hX : ContDiff ℝ 3 X)
    (hw : ContDiff ℝ 2 w) (hD : ContDiff ℝ 2 D) :
    let cl := projIcc 0 T hT
    (∀ θ g t, X (θ,g) t = J θ t+g*D θ t-
      ∫ r in (0 : ℝ)..t.val,w θ (cl r)*a (X (θ,g) (cl r))) →
    ∀ g θ (t : Icc (0 : ℝ) T),
      let P := deriv (fun x => X (x,g)) θ
      let Q := deriv (deriv (fun x => X (x,g))) θ
      let G := fun x => fderiv ℝ X (x,g) ((0 : ℝ),1)
      let Y := deriv G θ
      let R := deriv (deriv G) θ
      R t = deriv (deriv D) θ t-
        ∫ r in (0 : ℝ)..t.val,
          let s := cl r
          let x := X (θ,g) s
          let a₁ := deriv a
          let a₂ := deriv a₁
          let a₃ := deriv a₂
          w θ s*a₁ x*R s+2*(deriv w θ s*a₁ x+w θ s*a₂ x*P s)*Y s+
            (deriv (deriv w) θ s*a₁ x+2*deriv w θ s*a₂ x*P s+
              w θ s*(a₃ x*(P s)^2+a₂ x*Q s))*G θ s := by
  intro cl hEq g θ t P Q G Y R
  let E := C(Icc (0 : ℝ) T,ℝ)
  let X₁ := fun x => X (x,g)
  have hX₁ : ContDiff ℝ 2 X₁ := (hX.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have ha₁ : ContDiff ℝ 2 (deriv a) := (show ContDiff ℝ (2+1) a from ha).deriv'
  have hG : ContDiff ℝ 2 G := (hX.contDiff_fderiv_apply (by norm_num)).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
  let A := fun x => w x*scalarPathComposition (deriv a) ha₁.continuous (X₁ x)
  have hA := weightedPath_second_jet w X₁ hw hX₁ ha₁
  change ContDiff ℝ 2 A ∧ _ at hA
  have hG₁ (x : ℝ) (s : Icc (0 : ℝ) T) :
      G x s = D x s-∫ r in (0 : ℝ)..s.val,A x (cl r)*G x (cl r)+(0 : E) (cl r) := by
    let I := fun z : ℝ => J x+z • D x
    have hI : HasDerivAt I (D x) g := by
      change HasDerivAt ((fun _ : ℝ => J x)+fun z => z • D x) _ g
      simpa only [id_eq,one_smul,zero_add] using
        (hasDerivAt_const g (J x)).add ((hasDerivAt_id g).smul_const (D x))
    have hEmbed : HasDerivAt (fun z : ℝ => (x,z)) ((0 : ℝ),1) g :=
      (hasDerivAt_const g x).prodMk (hasDerivAt_id g)
    have hVar : HasDerivAt (fun z => X (x,z)) (G x) g :=
      ((hX.differentiable (by norm_num) (x,g)).hasFDerivAt.comp_hasDerivAt g hEmbed)
    have h := lamperti_path_derivative_eq hT ha.continuous ha₁.continuous
      (fun u => ((ha.differentiable (by norm_num)) u).hasDerivAt)
      hI (hasDerivAt_const g (w x)) hVar (Eventually.of_forall (hEq x)) s
    have hZero (x : Icc (0 : ℝ) T) : (0 : E) x = 0 := rfl
    simpa only [A,X₁,cl,ContinuousMap.mul_apply,scalarPathComposition_apply,
      hZero,zero_mul,add_zero] using h
  have h := damped_path_second_derivative_eq hT hD hA.1
    (contDiff_const (c := (0 : E))) hG hG₁ θ t
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [cl,A]
  rw [(hA.2 θ (projIcc 0 T hT r)).1,(hA.2 θ (projIcc 0 T hT r)).2]
  simp only [deriv_const',ContinuousMap.zero_apply,add_zero,X₁,ContinuousMap.mul_apply,
    scalarPathComposition_apply]
  rfl

/-- The second height jet has only square-height sources, besides the
linear damping of the jet itself. -/
theorem lamperti_height_second_derivative_eq
    {T : ℝ} (hT : 0 ≤ T) (J w X : ℝ → C(Icc (0 : ℝ) T,ℝ))
    {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hX : ContDiff ℝ 2 X)
    (hw : ContDiff ℝ 2 w) (hJ : ContDiff ℝ 2 J) :
    let cl := projIcc 0 T hT
    (∀ θ t, X θ t = J θ t-∫ r in (0 : ℝ)..t.val,w θ (cl r)*a (X θ (cl r))) →
    ∀ θ (t : Icc (0 : ℝ) T),
      let P := deriv X θ
      let Q := deriv (deriv X) θ
      Q t = deriv (deriv J) θ t-
        ∫ r in (0 : ℝ)..t.val,
          let s := cl r
          let x := X θ s
          w θ s*deriv a x*Q s+2*deriv w θ s*deriv a x*P s+
            w θ s*deriv (deriv a) x*(P s)^2+deriv (deriv w) θ s*a x := by
  intro cl hEq θ t P Q
  let E := C(Icc (0 : ℝ) T,ℝ)
  have ha₁ : ContDiff ℝ 1 (deriv a) := (show ContDiff ℝ (1+1) a from ha).deriv'
  have hDa (x : ℝ) : HasDerivAt a (deriv a x) x := ((ha.differentiable (by norm_num)) x).hasDerivAt
  have hDa' (x : ℝ) : HasDerivAt (deriv a) (deriv (deriv a) x) x :=
    ((ha₁.differentiable (by norm_num)) x).hasDerivAt
  have hd {F : ℝ → E} (hF : ContDiff ℝ 2 F) (x : ℝ) : HasDerivAt F (deriv F x) x :=
    ((hF.differentiable (by norm_num)) x).hasDerivAt
  have hdd {F : ℝ → E} (hF : ContDiff ℝ 2 F) (x : ℝ) :
      HasDerivAt (deriv F) (deriv (deriv F) x) x :=
    (((show ContDiff ℝ (1+1) F from hF).deriv'.differentiable (by norm_num)) x).hasDerivAt
  have hP (x : ℝ) (t : Icc (0 : ℝ) T) := lamperti_path_derivative_eq hT ha.continuous ha₁.continuous
    hDa (hd hJ x) (hd hw x) (hd hX x) (Eventually.of_forall hEq) t
  have hh := lamperti_mixed_path_derivative_eq hT ha.continuous ha₁.continuous (ha₁.continuous_deriv le_rfl)
    hDa hDa' (hdd hJ θ) (hd hw θ) (hdd hw θ) (hd hX θ) (hdd hX θ) (Eventually.of_forall hP) t
  rw [hh]
  congr 1
  exact intervalIntegral.integral_congr (fun r _ => by dsimp only [P,Q]; ring)

/-- Two reserve derivatives of the height jet have the original damping
and sources containing one height direction. -/
theorem lamperti_height_reserve_reserve_derivative_eq
    {T : ℝ} (hT : 0 ≤ T) (J D w : ℝ → C(Icc (0 : ℝ) T,ℝ))
    (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ)) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 3 a) (hX : ContDiff ℝ 3 X) (hJ : Differentiable ℝ J)
    (hD : Differentiable ℝ D) (hw : Differentiable ℝ w) :
    let cl := projIcc 0 T hT
    (∀ θ g t, X (θ,g) t = J θ t+g*D θ t-
      ∫ r in (0 : ℝ)..t.val,w θ (cl r)*a (X (θ,g) (cl r))) →
    ∀ θ g (t : Icc (0 : ℝ) T),
      let G := deriv (fun z => X (θ,z)) g
      let H := deriv (deriv (fun z => X (θ,z))) g
      let P := fun z => fderiv ℝ X (θ,z) ((1 : ℝ),0)
      let Y := deriv P g
      let R := deriv (deriv P) g
      R t = -(∫ r in (0 : ℝ)..t.val,
        let s := cl r
        let x := X (θ,g) s
        let a₁ := deriv a
        let a₂ := deriv a₁
        let a₃ := deriv a₂
        w θ s*a₁ x*R s+2*w θ s*a₂ x*G s*Y s+
          (w θ s*(a₃ x*(G s)^2+a₂ x*H s))*P g s+
          deriv w θ s*(a₂ x*(G s)^2+a₁ x*H s)) := by
  intro cl hEq θ g t G H P Y R
  let E := C(Icc (0 : ℝ) T,ℝ)
  let X₁ := fun z => X (θ,z)
  have hX₁ : ContDiff ℝ 2 X₁ := (hX.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have ha₂ : ContDiff ℝ 2 a := ha.of_le (by norm_num)
  have ha₁ : ContDiff ℝ 2 (deriv a) := (show ContDiff ℝ (2+1) a from ha).deriv'
  have hP : ContDiff ℝ 2 P := (hX.contDiff_fderiv_apply (by norm_num)).comp
    ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  let A := fun z => w θ*scalarPathComposition (deriv a) ha₁.continuous (X₁ z)
  let b := fun z => deriv w θ*scalarPathComposition a ha₂.continuous (X₁ z)
  let L := fun z : ℝ => deriv J θ+z • deriv D θ
  have hA := weightedPath_second_jet (fun _ : ℝ => w θ) X₁ contDiff_const hX₁ ha₁
  have hb := weightedPath_second_jet (fun _ : ℝ => deriv w θ) X₁ contDiff_const hX₁ ha₂
  change ContDiff ℝ 2 A ∧ _ at hA
  change ContDiff ℝ 2 b ∧ _ at hb
  have hL : ContDiff ℝ 2 L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hL' : deriv L = fun _ => deriv D θ := by
    funext z
    have hLd := (hasDerivAt_const z (deriv J θ)).add ((hasDerivAt_id z).smul_const (deriv D θ))
    have hLd' : HasDerivAt L (deriv D θ) z := by
      change HasDerivAt ((fun _ : ℝ => deriv J θ)+fun x => x • deriv D θ) (deriv D θ) z
      simpa only [id_eq,one_smul,zero_add] using hLd
    exact hLd'.deriv
  have hEqP (z : ℝ) (s : Icc (0 : ℝ) T) : P z s = L z s-
      ∫ r in (0 : ℝ)..s.val,A z (cl r)*P z (cl r)+b z (cl r) := by
    have hJz : HasDerivAt (fun x => J x+z • D x) (L z) θ :=
      (hJ θ).hasDerivAt.add ((hD θ).hasDerivAt.const_smul z)
    have hEmbed : HasDerivAt (fun x : ℝ => (x,z)) ((1 : ℝ),0) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ z)
    have hVar : HasDerivAt (fun x => X (x,z)) (P z) θ :=
      (hX.differentiable (by norm_num) (θ,z)).hasFDerivAt.comp_hasDerivAt θ hEmbed
    have h := lamperti_path_derivative_eq hT ha.continuous ha₁.continuous
      (fun x => ((ha.differentiable (by norm_num)) x).hasDerivAt)
      hJz (hw θ).hasDerivAt hVar (Eventually.of_forall (fun x => hEq x z)) s
    simpa only [L,A,b,X₁,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      smul_eq_mul,scalarPathComposition_apply] using h
  have h := damped_path_second_derivative_eq hT hL hA.1 hb.1 hP hEqP g t
  rw [h,hL']
  simp only [deriv_const,ContinuousMap.zero_apply,zero_sub]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [cl,A,b]
  rw [(hA.2 g (projIcc 0 T hT r)).1,(hA.2 g (projIcc 0 T hT r)).2,
    (hb.2 g (projIcc 0 T hT r)).2]
  simp only [X₁,ContinuousMap.mul_apply,scalarPathComposition_apply,deriv_const',
    ContinuousMap.zero_apply,zero_mul,zero_add]
  dsimp only [G,H,Y,R]
  ring

/-- The two orders of the mixed height and Gaussian path derivative
coincide, so one estimate controls either order in the score. -/
theorem deriv_height_reserve_eq_deriv_reserve_height
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ × ℝ → E} (hX : ContDiff ℝ 2 X) (θ g : ℝ) :
    deriv (fun z => fderiv ℝ X (θ,z) ((1 : ℝ),0)) g =
      deriv (fun t => fderiv ℝ X (t,g) ((0 : ℝ),1)) θ := by
  let p := (θ,g)
  let e₁ := ((1 : ℝ),(0 : ℝ))
  let e₂ := ((0 : ℝ),(1 : ℝ))
  have hC : ContDiff ℝ 1 (fderiv ℝ X) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1+1) X from hX)).2.2
  have hD := ((hC.differentiable (by norm_num)) p).hasFDerivAt
  have h₁ : HasDerivAt (fun t : ℝ => (t,g)) e₁ θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ g)
  have h₂ : HasDerivAt (fun z : ℝ => (θ,z)) e₂ g :=
    (hasDerivAt_const g θ).prodMk (hasDerivAt_id g)
  have hLeft := (ContinuousLinearMap.apply ℝ E e₁).hasFDerivAt.comp_hasDerivAt g
    (hD.comp_hasDerivAt g h₂)
  have hRight := (ContinuousLinearMap.apply ℝ E e₂).hasFDerivAt.comp_hasDerivAt θ
    (hD.comp_hasDerivAt θ h₁)
  rw [show deriv (fun z => fderiv ℝ X (θ,z) ((1 : ℝ),0)) g = _ from hLeft.deriv,
    show deriv (fun t => fderiv ℝ X (t,g) ((0 : ℝ),1)) θ = _ from hRight.deriv]
  exact hX.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness]) e₂ e₁

end DufetelleMath.MathematicalFinance
