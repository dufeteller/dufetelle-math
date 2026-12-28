/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SmoothVarianceClockConditionalTerminalFlow
import Foundations.Analysis.TranslatedDirectionalJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Agreement of physical terminal score jets with affine reference path jets. -/

open Filter Set MeasureTheory
open scoped ContDiff Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

/-- A smooth extension of a physical height segment agrees locally with
an affine reserved flow around each point of the segment. This gives
agreement of the derivatives used by the density scores at both ends. -/
theorem exists_affine_reserved_flow_locally_eq
    {T : ℝ} (hT : 0 ≤ T) (u k q V input noise : C(Icc (0 : ℝ) T,ℝ))
    (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ)) (χ : ℝ → ℝ) (θ : ℝ)
    (hχ : χ =ᶠ[𝓝 θ] id) (hV : ∀ t, 0 ≤ V t)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hSign : ∀ x, 0 ≤ deriv a x)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let A := ∫ s in (0 : ℝ)..T,q (cl s)
    let load := fun (v : C(I,ℝ)) (r : I) =>
      (∫ s in (0 : ℝ)..r.val,v (cl s)*q (cl s))/Real.sqrt A
    (∀ t g r, X (t,g) r = input r+χ t*noise r+g*load (u+χ t • k) r-
      ∫ s in (0 : ℝ)..r.val,((u+χ t • k) (cl s))^2*V (cl s)*a (X (t,g) (cl s))) →
    ∃ Y : ℝ × ℝ → C(I,ℝ), ContDiff ℝ 3 Y ∧
      (∀ t g r, Y (t,g) r = (input+θ • noise) r+t*noise r+g*load ((u+θ • k)+t • k) r-
        ∫ s in (0 : ℝ)..r.val,(((u+θ • k)+t • k) (cl s))^2*V (cl s)*a (Y (t,g) (cl s))) ∧
      ∀ g : ℝ, (fun p : ℝ × ℝ => X (θ+p.1,p.2)) =ᶠ[𝓝 ((0 : ℝ),g)] Y := by
  intro I cl A load hEq
  let P := C(I,ℝ)
  let u₁ := fun t : ℝ => (u+θ • k)+t • k
  let J := fun t : ℝ => (input+θ • noise)+t • noise
  have huC : ContDiff ℝ 3 u₁ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hJC : ContDiff ℝ 3 J := contDiff_const.add (contDiff_id.smul contDiff_const)
  obtain ⟨Y,hY,hYE⟩ := exists_contDiff_varianceClock_reserved_flow hT u₁ J q V hV
    (by decide : (3 : ℕ) ≠ 0) ha huC hJC hSign hL hB hLip hBound
  refine ⟨Y,hY,fun t g r => hYE t g r,fun g => ?_⟩
  have hθ : Tendsto (fun p : ℝ × ℝ => θ+p.1) (𝓝 ((0 : ℝ),g)) (𝓝 θ) := by
    have h : Continuous (fun p : ℝ × ℝ => θ+p.1) := continuous_const.add continuous_fst
    have he : Tendsto (fun p : ℝ × ℝ => θ+p.1) (𝓝 ((0 : ℝ),g)) (𝓝 (θ+0)) := h.continuousAt
    simpa only [add_zero] using he
  filter_upwards [hθ.eventually hχ] with z hz
  change χ (θ+z.1) = θ+z.1 at hz
  let drive : P := (Real.sqrt A)⁻¹ • timePrimitiveContinuousMap hT (u₁ z.1*q)
  let inp := J z.1+z.2 • drive
  let weight := (u₁ z.1)^2*V
  have hDrive (r : I) : drive r = load (u₁ z.1) r := by
    change (Real.sqrt A)⁻¹*(∫ s in (0 : ℝ)..r.val,u₁ z.1 (cl s)*q (cl s)) = _
    dsimp only [load]
    rw [div_eq_mul_inv,mul_comm]
  have hInp (r : I) : inp r = J z.1 r+z.2*load (u₁ z.1) r := by
    change J z.1 r+z.2*drive r = _
    rw [hDrive]
  have hU : u+χ (θ+z.1) • k = u₁ z.1 := by rw [hz,add_smul]; exact (add_assoc _ _ _).symm
  have hInput (r : I) : input r+χ (θ+z.1)*noise r = J z.1 r := by
    rw [hz]
    change input r+(θ+z.1)*noise r = input r+θ*noise r+z.1*noise r
    ring
  apply eq_dissipative_lamperti_paths hT inp weight _ _
    (fun x => ((ha.differentiable (by norm_num)) x).hasDerivAt)
    (ha.continuous_deriv (by norm_num)) hSign (fun r => mul_nonneg (sq_nonneg _) (hV r))
  · intro r
    have he := hEq (θ+z.1) z.2 r
    rw [hU,hInput] at he
    rw [hInp]
    exact he
  · intro r
    rw [hInp]
    exact hYE z.1 z.2 r

/-- Differentiating the terminal value of a path amounts to evaluating
its directional derivative. The identity can be iterated for higher jets. -/
theorem fderiv_continuousMap_eval_apply
    {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → C(I,ℝ)} {p : E} (hX : DifferentiableAt ℝ X p) (t : I) (v : E) :
    fderiv ℝ (fun z => X z t) p v = fderiv ℝ X p v t := by
  have h := (ContinuousMap.evalCLM ℝ t : C(I,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp p hX.hasFDerivAt
  exact congrArg (fun A : E →L[ℝ] ℝ => A v) h.fderiv

/-- The designated Gaussian Jacobian of a differentiable terminal path
is the evaluated derivative in the reserve coordinate. -/
theorem gaussian_terminal_jacobian_eq_path_reserve_jet
    {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (X : ℝ × ℝ → C(I,ℝ)) (F : ℝ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hX : ContDiff ℝ 1 X) (t : I) (hF : ∀ θ g, F θ g = X (θ,g) t)
    (hJ : ∀ θ g, HasDerivAt (F θ) (J θ g) g) (θ g : ℝ) :
    J θ g = fderiv ℝ X (θ,g) ((0 : ℝ),1) t := by
  have hLine : HasDerivAt (fun z : ℝ => (θ,z)) ((0 : ℝ),1) g :=
    (hasDerivAt_const g θ).prodMk (hasDerivAt_id g)
  have hD : DifferentiableAt ℝ X (θ,g) := (hX.differentiable (by norm_num)) (θ,g)
  have hEval := (ContinuousMap.evalCLM ℝ t : C(I,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp (θ,g) hD.hasFDerivAt
  have hh := hEval.comp_hasDerivAt g hLine
  have he : ((fun p => X p t) ∘ fun z : ℝ => (θ,z)) = F θ := funext (fun g => (hF θ g).symm)
  change HasDerivAt ((fun p => X p t) ∘ fun z : ℝ => (θ,z)) _ g at hh
  rw [he] at hh
  exact (hJ θ g).unique hh

private theorem contDiff_fixed_directional_derivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E} {n : ℕ∞ω}
    (h : ContDiff ℝ (n+1) f) (v : ℝ × ℝ) : ContDiff ℝ n (fun p => fderiv ℝ f p v) :=
  (h.contDiff_fderiv_apply le_rfl).comp (contDiff_id.prodMk contDiff_const)

private theorem fderiv_fixed_direction_swap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    (h : ContDiff ℝ 2 f) (p u v : ℝ × ℝ) :
    fderiv ℝ (fun x => fderiv ℝ f x u) p v = fderiv ℝ (fun x => fderiv ℝ f x v) p u := by
  have hC : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1+1) f from h)).2.2
  have hD := ((hC.differentiable (by norm_num)) p).hasFDerivAt
  have hU := ((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp p hD).fderiv
  have hV := ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp p hD).fderiv
  change fderiv ℝ (fun x => fderiv ℝ f x u) p = _ at hU
  change fderiv ℝ (fun x => fderiv ℝ f x v) p = _ at hV
  rw [hU,hV]
  exact h.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness]) v u

/-- The terminal Gaussian score jets are evaluations of the exact
height and Gaussian path derivatives. The order of the three mixed
partials can be chosen to agree with the corresponding Volterra budgets. -/
theorem gaussian_terminal_score_jets_eq_path_evaluations
    {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (X : ℝ × ℝ → C(I,ℝ)) (F : ℝ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hX : ContDiff ℝ 3 X) (t : I) (hF : ∀ θ g, F θ g = X (θ,g) t)
    (hJ : ∀ θ g, HasDerivAt (F θ) (J θ g) g) (θ g : ℝ) :
    let f := fun z : ℝ × ℝ => F z.1 z.2
    let jac := fun z : ℝ × ℝ => J z.1 z.2
    let k := fun (H : ℝ × ℝ → ℝ) z => fderiv ℝ H z ((1 : ℝ),0)
    let s := fun (H : ℝ × ℝ → ℝ) z => fderiv ℝ H z ((0 : ℝ),1)
    let kp := fun (H : ℝ × ℝ → C(I,ℝ)) z => fderiv ℝ H z ((1 : ℝ),0)
    let sp := fun (H : ℝ × ℝ → C(I,ℝ)) z => fderiv ℝ H z ((0 : ℝ),1)
    let p := (θ,g)
    k f p = kp X p t ∧ jac p = sp X p t ∧
    k jac p = kp (sp X) p t ∧ k (s jac) p = sp (sp (kp X)) p t ∧
    s jac p = sp (sp X) p t ∧ s (s jac) p = sp (sp (sp X)) p t ∧
    k (k f) p = kp (kp X) p t ∧ k (k jac) p = kp (kp (sp X)) p t := by
  intro f jac k s kp sp p
  have hX₂ : ContDiff ℝ 2 X := hX.of_le (by norm_num)
  have hf : f = fun z => X z t := funext (fun z => hF z.1 z.2)
  have hjac : jac = fun z => sp X z t := funext (fun z =>
    gaussian_terminal_jacobian_eq_path_reserve_jet X F J (hX.of_le (by norm_num)) t hF hJ z.1 z.2)
  have hK : ContDiff ℝ 2 (kp X) := contDiff_fixed_directional_derivative hX (1,0)
  have hG : ContDiff ℝ 2 (sp X) := contDiff_fixed_directional_derivative hX (0,1)
  have hKK : ContDiff ℝ 1 (kp (kp X)) := contDiff_fixed_directional_derivative hK (1,0)
  have hKG : ContDiff ℝ 1 (kp (sp X)) := contDiff_fixed_directional_derivative hG (1,0)
  have hGG : ContDiff ℝ 1 (sp (sp X)) := contDiff_fixed_directional_derivative hG (0,1)
  have hEval {Y : ℝ × ℝ → C(I,ℝ)} {n : ℕ∞ω} (hn : n ≠ 0) (hY : ContDiff ℝ n Y) (v z : ℝ × ℝ) :
      fderiv ℝ (fun z => Y z t) z v = fderiv ℝ Y z v t :=
    fderiv_continuousMap_eval_apply ((hY.differentiable hn) z) t v
  have hk (z : ℝ × ℝ) : k f z = kp X z t := by rw [hf]; exact hEval (by norm_num) hX (1,0) z
  have hkj (z : ℝ × ℝ) : k jac z = kp (sp X) z t := by rw [hjac]; exact hEval (by norm_num) hG (1,0) z
  have hsj (z : ℝ × ℝ) : s jac z = sp (sp X) z t := by rw [hjac]; exact hEval (by norm_num) hG (0,1) z
  have hSwap : kp (sp X) = sp (kp X) :=
    funext (fun z => fderiv_fixed_direction_swap hX₂ z (0,1) (1,0))
  have hP₂ : k (s jac) p = sp (sp (kp X)) p t := by
    rw [funext hsj]
    have hEq := hEval (by norm_num) hGG (1,0) p
    change k (fun z => sp (sp X) z t) p = kp (sp (sp X)) p t at hEq
    rw [hEq]
    have hComm : kp (sp (sp X)) p = sp (kp (sp X)) p := fderiv_fixed_direction_swap hG p (0,1) (1,0)
    rw [hComm,hSwap]
  refine ⟨hk p,congrFun hjac p,hkj p,hP₂,hsj p,?_,?_,?_⟩
  · rw [funext hsj]
    exact hEval (by norm_num) hGG (0,1) p
  · rw [funext hk]
    exact hEval (by norm_num) hK (1,0) p
  · rw [funext hkj]
    exact hEval (by norm_num) hKG (1,0) p

/-- On a physical affine height segment, all terminal jets used by the
Gaussian scores agree with the evaluated jets of an affine reference
cell based at the current control. -/
theorem exists_affine_reference_for_terminal_score_jets
    {T : ℝ} (hT : 0 ≤ T) (u k q V input noise : C(Icc (0 : ℝ) T,ℝ))
    (X : ℝ × ℝ → C(Icc (0 : ℝ) T,ℝ)) (F J : ℝ → ℝ → ℝ) (χ : ℝ → ℝ) (θ : ℝ)
    (hχ : χ =ᶠ[𝓝 θ] id) (hV : ∀ t, 0 ≤ V t)
    (hX : ContDiff ℝ 3 X)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hSign : ∀ x, 0 ≤ deriv a x)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B) :
    let I := Icc (0 : ℝ) T
    let cl := projIcc 0 T hT
    let A := ∫ s in (0 : ℝ)..T,q (cl s)
    let load := fun (v : C(I,ℝ)) (r : I) =>
      (∫ s in (0 : ℝ)..r.val,v (cl s)*q (cl s))/Real.sqrt A
    let terminal : I := ⟨T,hT,le_rfl⟩
    (∀ t g r, X (t,g) r = input r+χ t*noise r+g*load (u+χ t • k) r-
      ∫ s in (0 : ℝ)..r.val,((u+χ t • k) (cl s))^2*V (cl s)*a (X (t,g) (cl s))) →
    (∀ t g, F t g = X (t,g) terminal) → (∀ t g, HasDerivAt (F t) (J t g) g) →
    ∃ Y : ℝ × ℝ → C(I,ℝ), ContDiff ℝ 3 Y ∧
      (∀ t g r, Y (t,g) r = (input+θ • noise) r+t*noise r+g*load ((u+θ • k)+t • k) r-
        ∫ s in (0 : ℝ)..r.val,(((u+θ • k)+t • k) (cl s))^2*V (cl s)*a (Y (t,g) (cl s))) ∧
      let f := fun z : ℝ × ℝ => F z.1 z.2
      let jac := fun z : ℝ × ℝ => J z.1 z.2
      let dh := fun (H : ℝ × ℝ → ℝ) z => fderiv ℝ H z ((1 : ℝ),0)
      let dg := fun (H : ℝ × ℝ → ℝ) z => fderiv ℝ H z ((0 : ℝ),1)
      let Dh := fun (H : ℝ × ℝ → C(I,ℝ)) z => fderiv ℝ H z ((1 : ℝ),0)
      let Dg := fun (H : ℝ × ℝ → C(I,ℝ)) z => fderiv ℝ H z ((0 : ℝ),1)
      ∀ g,
        let p := (θ,g)
        let p₀ := ((0 : ℝ),g)
        dh f p = Dh Y p₀ terminal ∧ jac p = Dg Y p₀ terminal ∧
        dh jac p = Dh (Dg Y) p₀ terminal ∧ dh (dg jac) p = Dg (Dg (Dh Y)) p₀ terminal ∧
        dg jac p = Dg (Dg Y) p₀ terminal ∧ dg (dg jac) p = Dg (Dg (Dg Y)) p₀ terminal ∧
        dh (dh f) p = Dh (Dh Y) p₀ terminal ∧ dh (dh jac) p = Dh (Dh (Dg Y)) p₀ terminal := by
  intro I cl A load terminal hEq hF hJ
  obtain ⟨Y,hYC,hYE,hLocal⟩ := exists_affine_reserved_flow_locally_eq hT u k q V input noise X χ θ hχ hV
    ha hSign hL hB hLip hBound hEq
  refine ⟨Y,hYC,hYE,?_⟩
  intro f jac dh dg Dh Dg g p p₀
  have he : (fun z : ℝ × ℝ => X (((θ : ℝ),(0 : ℝ))+z)) =ᶠ[𝓝 p₀] Y := by
    have hShift : (fun z : ℝ × ℝ => X (((θ : ℝ),(0 : ℝ))+z)) = fun z => X (θ+z.1,z.2) := by
      funext z
      obtain ⟨r,v⟩ := z
      simp only [Prod.mk_add_mk,zero_add]
    rw [hShift]
    exact hLocal g
  obtain ⟨_,h₁,h₂,h₃⟩ := DufetelleMath.Analysis.directional_jets_eq_of_eventuallyEq_translate hX he
  have hBase := gaussian_terminal_score_jets_eq_path_evaluations X F J hX terminal hF hJ θ g
  have hh₁ : Dh X p = Dh Y p₀ := by simpa only [p₀,p,Prod.mk_add_mk,add_zero,zero_add] using h₁ (1,0)
  have hh₂ : Dg X p = Dg Y p₀ := by simpa only [p₀,p,Prod.mk_add_mk,add_zero,zero_add] using h₁ (0,1)
  have hh₃ : Dh (Dg X) p = Dh (Dg Y) p₀ := by
    simpa only [p₀,p,Prod.mk_add_mk,add_zero,zero_add] using h₂ (0,1) (1,0)
  have hh₄ : Dg (Dg (Dh X)) p = Dg (Dg (Dh Y)) p₀ := by
    simpa only [p₀,p,Prod.mk_add_mk,add_zero,zero_add] using h₃ (1,0) (0,1) (0,1)
  have hh₅ : Dg (Dg X) p = Dg (Dg Y) p₀ := by
    simpa only [p₀,p,Prod.mk_add_mk,add_zero,zero_add] using h₂ (0,1) (0,1)
  have hh₆ : Dg (Dg (Dg X)) p = Dg (Dg (Dg Y)) p₀ := by
    simpa only [p₀,p,Prod.mk_add_mk,add_zero,zero_add] using h₃ (0,1) (0,1) (0,1)
  have hh₇ : Dh (Dh X) p = Dh (Dh Y) p₀ := by
    simpa only [p₀,p,Prod.mk_add_mk,add_zero,zero_add] using h₂ (1,0) (1,0)
  have hh₈ : Dh (Dh (Dg X)) p = Dh (Dh (Dg Y)) p₀ := by
    simpa only [p₀,p,Prod.mk_add_mk,add_zero,zero_add] using h₃ (0,1) (1,0) (1,0)
  change dh f p = Dh X p terminal ∧ jac p = Dg X p terminal ∧
    dh jac p = Dh (Dg X) p terminal ∧ dh (dg jac) p = Dg (Dg (Dh X)) p terminal ∧
    dg jac p = Dg (Dg X) p terminal ∧ dg (dg jac) p = Dg (Dg (Dg X)) p terminal ∧
    dh (dh f) p = Dh (Dh X) p terminal ∧ dh (dh jac) p = Dh (Dh (Dg X)) p terminal at hBase
  rwa [hh₁,hh₂,hh₃,hh₄,hh₅,hh₆,hh₇,hh₈] at hBase

end DufetelleMath.MathematicalFinance
