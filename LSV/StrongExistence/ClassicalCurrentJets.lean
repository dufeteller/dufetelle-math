/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ClassicalConditionalLogJets
import LSV.SpatialC2JetLinearity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Continuity of the comparator's currents from its original spatial
jets and the smooth periodic coefficients. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace LSV

/-- Continuity of the first directional derivative of a product from
continuity of the same first derivatives of both factors. -/
theorem continuousOn_spatial_product_partial {T Lx Ly : ℝ} (v : ℝ × ℝ)
    (F G : ℝ × (ℝ × ℝ) → ℝ)
    (hF : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun z => F (t,z)))
    (hG : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun z => G (t,z))) :
    let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
    ContinuousOn F S → ContinuousOn G S →
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialDirectionalPartial v (fun z => F (w.1,z)) w.2) S →
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialDirectionalPartial v (fun z => G (w.1,z)) w.2) S →
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialDirectionalPartial v (fun z => F (w.1,z)*G (w.1,z)) w.2) S := by
  intro S cF cG cFv cGv
  refine ((cFv.mul cG).add (cF.mul cGv)).congr ?_
  intro w hw
  change spatialDirectionalPartial v (fun z => F (w.1,z)*G (w.1,z)) w.2 = _
  rw [spatialDirectionalPartial_mul v _ _ (hF w.1 hw.1) (hG w.1 hw.1)]
  rfl

/-- The continuous quadratic spatial jet of a product uses only
the two original second-order directional jets. -/
theorem continuousOn_spatial_product_twice {T Lx Ly : ℝ} (v u : ℝ × ℝ)
    (F G : ℝ × (ℝ × ℝ) → ℝ)
    (hF : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z)))
    (hG : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => G (t,z))) :
    let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
    let D := fun v (F : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) =>
      spatialDirectionalPartial v (fun z => F (w.1,z)) w.2
    let D2 := fun (F : ℝ × (ℝ × ℝ) → ℝ) (w : ℝ × (ℝ × ℝ)) =>
      spatialDirectionalPartial u (spatialDirectionalPartial v (fun z => F (w.1,z))) w.2
    ContinuousOn F S → ContinuousOn G S →
    ContinuousOn (D v F) S → ContinuousOn (D v G) S →
    ContinuousOn (D u F) S → ContinuousOn (D u G) S →
    ContinuousOn (D2 F) S → ContinuousOn (D2 G) S →
    ContinuousOn (D2 fun w => F w*G w) S := by
  intro S D D2 cF cG cFv cGv cFu cGu cF2 cG2
  refine ((((cF2.mul cG).add (cFv.mul cGu)).add (cFu.mul cGv)).add (cF.mul cG2)).congr ?_
  intro w hw
  change spatialDirectionalPartial u (spatialDirectionalPartial v (fun z => F (w.1,z)*G (w.1,z))) w.2 = _
  rw [spatialDirectionalPartial_twice_mul v u _ _ (hF w.1 hw.1) (hG w.1 hw.1)]
  rfl

/-- A jointly smooth coefficient has the six continuous spatial jets
used by the periodic equation. -/
theorem continuousOn_spatial_smooth_jets {T Lx Ly : ℝ} (hT : 0 < T)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : ContDiffOn ℝ 2 F (Icc 0 T ×ˢ univ)) (j : Fin 6) :
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialTestJet (fun z => F (w.1,z)) j w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  have ss : S ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  fin_cases j
  · exact hF.continuousOn.mono ss
  · exact (continuousOn_spatial_fderiv hT (hF.of_le (by norm_num)) (1,0)).mono ss
  · exact (continuousOn_spatial_fderiv hT (hF.of_le (by norm_num)) (0,1)).mono ss
  · exact (continuousOn_spatial_fderiv_twice hT hF (1,0) (1,0)).mono ss
  · exact (continuousOn_spatial_fderiv_twice hT hF (1,0) (0,1)).mono ss
  · exact (continuousOn_spatial_fderiv_twice hT hF (0,1) (0,1)).mono ss

theorem continuousOn_spatial_product_jets {T Lx Ly : ℝ}
    (F G : ℝ × (ℝ × ℝ) → ℝ)
    (hF : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z)))
    (hG : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => G (t,z)))
    (cF : ∀ j : Fin 6, ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => F (w.1,z)) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (cG : ∀ j : Fin 6, ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => G (w.1,z)) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (j : Fin 6) : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => F (w.1,z)*G (w.1,z)) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  have dF t ht := (hF t ht).differentiable (by norm_num)
  have dG t ht := (hG t ht).differentiable (by norm_num)
  fin_cases j
  · exact (cF 0).mul (cG 0)
  · exact continuousOn_spatial_product_partial (1,0) F G dF dG (cF 0) (cG 0) (cF 1) (cG 1)
  · exact continuousOn_spatial_product_partial (0,1) F G dF dG (cF 0) (cG 0) (cF 2) (cG 2)
  · exact continuousOn_spatial_product_twice (1,0) (1,0) F G hF hG
      (cF 0) (cG 0) (cF 1) (cG 1) (cF 1) (cG 1) (cF 3) (cG 3)
  · exact continuousOn_spatial_product_twice (1,0) (0,1) F G hF hG
      (cF 0) (cG 0) (cF 1) (cG 1) (cF 2) (cG 2) (cF 4) (cG 4)
  · exact continuousOn_spatial_product_twice (0,1) (0,1) F G hF hG
      (cF 0) (cG 0) (cF 2) (cG 2) (cF 2) (cG 2) (cF 5) (cG 5)

theorem spatialDirectionalPartial_exp (v : ℝ × ℝ) (F : ℝ × ℝ → ℝ)
    (hF : Differentiable ℝ F) :
    spatialDirectionalPartial v (fun z => Real.exp (F z)) =
      fun z => Real.exp (F z)*spatialDirectionalPartial v F z := by
  funext z
  unfold spatialDirectionalPartial
  rw [((hF z).hasFDerivAt.exp).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem spatialDirectionalPartial_twice_exp (v u : ℝ × ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) :
    spatialDirectionalPartial u (spatialDirectionalPartial v (fun z => Real.exp (F z))) =
      fun z => (Real.exp (F z)*spatialDirectionalPartial u F z)*spatialDirectionalPartial v F z+
        Real.exp (F z)*spatialDirectionalPartial u (spatialDirectionalPartial v F) z := by
  have hd := hF.differentiable (by norm_num)
  rw [spatialDirectionalPartial_exp v F hd,
    spatialDirectionalPartial_mul u _ _ hd.exp
      ((spatialDirectionalPartial_contDiff_one v F hF).differentiable (by norm_num)),
    spatialDirectionalPartial_exp u F hd]

theorem continuousOn_spatial_exp_jets {T Lx Ly : ℝ} (F : ℝ × (ℝ × ℝ) → ℝ)
    (hF : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z)))
    (cF : ∀ j : Fin 6, ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => F (w.1,z)) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (j : Fin 6) : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => Real.exp (F (w.1,z))) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  have cE : ContinuousOn (fun w => Real.exp (F w)) S := Real.continuous_exp.comp_continuousOn (cF 0)
  have first (v : ℝ × ℝ) (hv : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialDirectionalPartial v (fun z => F (w.1,z)) w.2) S) :
      ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialDirectionalPartial v (fun z => Real.exp (F (w.1,z))) w.2) S :=
    (cE.mul hv).congr (fun w hw => congrFun
      (spatialDirectionalPartial_exp v _ ((hF w.1 hw.1).differentiable (by norm_num))) w.2)
  have second (v u : ℝ × ℝ) (hv : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialDirectionalPartial v (fun z => F (w.1,z)) w.2) S) (hu : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialDirectionalPartial u (fun z => F (w.1,z)) w.2) S)
      (hvu : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
        spatialDirectionalPartial u (spatialDirectionalPartial v (fun z => F (w.1,z))) w.2) S) :
      ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
        spatialDirectionalPartial u (spatialDirectionalPartial v (fun z => Real.exp (F (w.1,z)))) w.2) S :=
    (((cE.mul hu).mul hv).add (cE.mul hvu)).congr (fun w hw => congrFun
      (spatialDirectionalPartial_twice_exp v u _ (hF w.1 hw.1)) w.2)
  fin_cases j
  · exact cE
  · exact first (1,0) (cF 1)
  · exact first (0,1) (cF 2)
  · exact second (1,0) (1,0) (cF 1) (cF 1) (cF 3)
  · exact second (1,0) (0,1) (cF 1) (cF 2) (cF 4)
  · exact second (0,1) (0,1) (cF 2) (cF 2) (cF 5)

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)

/-- The factor current and its divergence are continuous on the
closed cylinder under the original coefficient and classical jets. -/
theorem continuousOn_classical_factor_current (hT : 0 < T)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly) :
    let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
    let K := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalYCurrent (fun z => p.density (w.1,z)) w.2
    ContinuousOn K S ∧ ContinuousOn (fun w : ℝ × (ℝ × ℝ) => partialY (fun z => K (w.1,z)) w.2) S := by
  intro S K
  let A := fun w : ℝ × (ℝ × ℝ) => ((d w.1).eta w.2.2)^2
  let B := fun w : ℝ × (ℝ × ℝ) => (d w.1).b w.2.2
  let H := fun w => A w*p.density w
  let D := fun w => B w*p.density w
  let v : ℝ × ℝ := (0,1)
  have ss : S ⊆ Icc 0 T ×ˢ univ := fun w hw => ⟨hw.1,mem_univ _⟩
  have hA : ContDiffOn ℝ 2 A (Icc 0 T ×ˢ univ) :=
    ((hd.factor.of_le (by simp)).comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)).pow 2
  have hB : ContDiffOn ℝ 1 B (Icc 0 T ×ˢ univ) :=
    (hd.drift.of_le (by simp)).comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)
  have hAs (t : ℝ) : ContDiff ℝ 2 (fun z => A (t,z)) :=
    (((d t).seta.of_le (by simp)).comp contDiff_snd).pow 2
  have hBs (t : ℝ) : Differentiable ℝ (fun z => B (t,z)) :=
    ((d t).sb.differentiable (by simp)).comp differentiable_snd
  have cA := hA.continuousOn.mono ss
  have cB := hB.continuousOn.mono ss
  have cAy := (continuousOn_spatial_fderiv hT (hA.of_le (by norm_num)) v).mono ss
  have cBy := (continuousOn_spatial_fderiv hT hB v).mono ss
  have cAyy := (continuousOn_spatial_fderiv_twice hT hA v v).mono ss
  have cP := p.continuous_density
  have cPy := hj.partialY
  have cPyy := hj.jet cP p.spatial_regular 5
  have cHy := continuousOn_spatial_product_partial v _ p.density
    (fun t _ => (hAs t).differentiable (by norm_num))
    (fun t ht => (p.spatial_regular t ht).differentiable (by norm_num)) cA cP cAy cPy
  have cHyy := continuousOn_spatial_product_twice v v _ p.density
    (fun t _ => hAs t) p.spatial_regular cA cP cAy cPy cAy cPy cAyy cPyy
  have cDy := continuousOn_spatial_product_partial v _ p.density
    (fun t _ => hBs t)
    (fun t ht => (p.spatial_regular t ht).differentiable (by norm_num)) cB cP cBy cPy
  refine ⟨(cHy.div_const 2).sub (cB.mul cP),?_⟩
  apply ((cHyy.div_const 2).sub cDy).congr
  intro w hw
  let f := fun z => partialY (fun z' => H (w.1,z')) z
  let g := fun z => D (w.1,z)
  have cf : ContDiff ℝ 1 f := spatialDirectionalPartial_contDiff_one v _ ((hAs w.1).mul (p.spatial_regular w.1 hw.1))
  have cg : Differentiable ℝ g := (hBs w.1).mul ((p.spatial_regular w.1 hw.1).differentiable (by norm_num))
  have hk : (fun z => K (w.1,z)) = fun z => (1/2:ℝ)*f z + (-1:ℝ)*g z := by
    funext z
    change f z/2-g z=(1/2:ℝ)*f z+(-1:ℝ)*g z
    ring
  change spatialDirectionalPartial v (fun z => K (w.1,z)) w.2 = _
  rw [hk,spatialDirectionalPartial_add v _ _ ((cf.differentiable (by norm_num)).const_mul (1/2))
      (cg.const_mul (-1))]
  rw [spatialDirectionalPartial_const_mul v (1/2) f (cf.differentiable (by norm_num)),
    spatialDirectionalPartial_const_mul v (-1) g cg]
  change (1/2:ℝ)*spatialDirectionalPartial v f w.2+(-1:ℝ)*spatialDirectionalPartial v g w.2 =
    spatialDirectionalPartial v f w.2/2-spatialDirectionalPartial v g w.2
  ring

/-- The inverse moment and its square root have continuous spatial
jets obtained by differentiating the same two positive marginals. -/
theorem continuousOn_classical_inverse_moment_jets (hT : 0 < T) (hx : 0 ≤ Lx) (hy : 0 < Ly)
    (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)
    (k : ℝ) (j : Fin 6) :
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => ((classicalConditionalMoment (d w.1).Ly
        (fun u => p.density (w.1,u)) (d w.1).V z.1)⁻¹)^k) j w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
  let D := fun w => V w*p.density w
  let Q := fun w : ℝ × (ℝ × ℝ) => p.price (w.1,w.2.1)
  let N := fun w : ℝ × (ℝ × ℝ) => marginal Ly (fun z => D (w.1,z)) w.2.1
  let L := fun w => k*Real.log (Q w)+(-k)*Real.log (N w)
  have ss t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => D (t,z)) :=
    (((d t).sV.of_le (by simp)).mul (p.spatial_regular t ht))
  have cD := continuousOn_spatial_product_jets V p.density (fun t _ => (d t).sV.of_le (by simp))
    p.spatial_regular (continuousOn_spatial_smooth_jets hT V (hd.variance.of_le (by simp)))
    (hj.jet p.continuous_density p.spatial_regular)
  have cQ := p.continuousOn_price_lift_jets hT.le hx hy.le hj
  have cN := continuousOn_marginal_lift_jets hT.le hx hy.le D ss cD
  have q₀ t (ht : t ∈ Icc 0 T) z : 0 < Q (t,z) := p.price_pos hy t ht z.1
  have n₀ t (ht : t ∈ Icc 0 T) z : 0 < N (t,z) := by
    have hc : Continuous (fun y : ℝ => D (t,(z.1,y))) :=
      (ss t ht).continuous.comp (continuous_const.prodMk continuous_id)
    have hh := positive_period_integral (fun y => D (t,(z.1,y))) Ly hy hc
      (fun y => mul_pos ((d t).pV (z.1,y)) (p.positive t ht (z.1,y)))
    simpa only [N,marginal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hy.le] using hh
  have sq t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => Q (t,z)) :=
    (marginal_contDiff_two Ly _ (p.spatial_regular t ht)).comp contDiff_fst
  have sn t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => N (t,z)) :=
    (marginal_contDiff_two Ly _ (ss t ht)).comp contDiff_fst
  have slq t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => Real.log (Q (t,z))) :=
    (sq t ht).log (fun z => (q₀ t ht z).ne')
  have sln t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => Real.log (N (t,z))) :=
    (sn t ht).log (fun z => (n₀ t ht z).ne')
  have sL t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => L (t,z)) :=
    ((contDiff_const (c := k)).mul (slq t ht)).add ((contDiff_const (c := -k)).mul (sln t ht))
  have cL (j : Fin 6) : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => L (w.1,z)) j w.2) S := by
    have hq := continuousOn_spatial_log_jets sq (fun t ht z => (q₀ t ht z).ne') cQ j
    have hn := continuousOn_spatial_log_jets sn (fun t ht z => (n₀ t ht z).ne') cN j
    apply ((hq.const_mul k).add (hn.const_mul (-k))).congr
    intro w hw
    change spatialTestJet (fun z => k*Real.log (Q (w.1,z))+(-k)*Real.log (N (w.1,z))) j w.2 = _
    rw [spatialTestJet_c2_add _ _ (contDiff_const.mul (slq w.1 hw.1)) (contDiff_const.mul (sln w.1 hw.1)),
      spatialTestJet_c2_const_mul _ _ (slq w.1 hw.1),spatialTestJet_c2_const_mul _ _ (sln w.1 hw.1)]
    rfl
  refine (continuousOn_spatial_exp_jets L sL cL j).congr ?_
  intro w hw
  have hEq : (fun z => ((classicalConditionalMoment (d w.1).Ly
      (fun u => p.density (w.1,u)) (d w.1).V z.1)⁻¹)^k) =
      fun z => Real.exp (L (w.1,z)) := by
    funext z
    rw [perY w.1 hw.1,classicalConditionalMoment]
    change ((N (w.1,z)/Q (w.1,z))⁻¹)^k = Real.exp (k*Real.log (Q (w.1,z))+(-k)*Real.log (N (w.1,z)))
    rw [inv_div,Real.rpow_def_of_pos (div_pos (q₀ w.1 hw.1 z) (n₀ w.1 hw.1 z)),
      Real.log_div (q₀ w.1 hw.1 z).ne' (n₀ w.1 hw.1 z).ne']
    congr 1
    ring
  change spatialTestJet _ j w.2 = spatialTestJet (fun z => Real.exp (L (w.1,z))) j w.2
  rw [hEq]

/-- The calibrated classical price current and its divergence are
continuous under precisely the same classical jets as the density. -/
theorem continuousOn_classical_price_current (hT : 0 < T) (hx : 0 ≤ Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly) :
    let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
    let J := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalXCurrent (fun z => p.density (w.1,z)) w.2
    ContinuousOn J S ∧ ContinuousOn (fun w : ℝ × (ℝ × ℝ) => partialX (fun z => J (w.1,z)) w.2) S := by
  intro S J
  let M := fun w : ℝ × (ℝ × ℝ) => classicalConditionalMoment (d w.1).Ly
    (fun z => p.density (w.1,z)) (d w.1).V w.2.1
  let A := fun w : ℝ × (ℝ × ℝ) => (d w.1).a w.2.1*(d w.1).V w.2
  let K := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalMixedKernel w.2
  let P := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalPriceDensity (fun z => p.density (w.1,z)) w.2
  let C := fun w : ℝ × (ℝ × ℝ) => (d w.1).classicalMixedDensity (fun z => p.density (w.1,z)) w.2
  have hc t (ht : t ∈ Icc 0 T) :=
    (d t).classicalCurrents_regular (fun z => p.density (t,z)) (p.spatial_regular t ht)
      (p.positive t ht) (by rw [perX t ht,perY t ht]; exact p.periodic t ht)
  have hM t (ht : t ∈ Icc 0 T) :=
    classicalConditionalMoment_regular (d t).Lx (d t).Ly (d t).hLy (fun z => p.density (t,z))
      (d t).V (p.spatial_regular t ht) ((d t).sV.of_le (by simp)) (p.positive t ht) (d t).pV
      (by rw [perX t ht,perY t ht]; exact p.periodic t ht) (d t).per_V
  have sI t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => (M (t,z))⁻¹) :=
    ((hM t ht).1.comp contDiff_fst).inv (fun z => ((hM t ht).2.2 z.1).ne')
  have sR t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => (Real.sqrt (M (t,z)))⁻¹) :=
    (((hM t ht).1.comp contDiff_fst).sqrt (fun z => ((hM t ht).2.2 z.1).ne')).inv
      (fun z => (Real.sqrt_pos.mpr ((hM t ht).2.2 z.1)).ne')
  have sA t : ContDiff ℝ 2 (fun z => A (t,z)) :=
    (((d t).sa.of_le (by simp)).comp contDiff_fst).mul ((d t).sV.of_le (by simp))
  have sK t : ContDiff ℝ 2 (fun z => K (t,z)) := (d t).classicalMixedKernel_regular.1
  have hA : ContDiffOn ℝ 2 A (Icc 0 T ×ˢ univ) :=
    ((hd.price.of_le (by simp)).comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
      (fun w hw => ⟨hw.1,mem_univ _⟩)).mul (hd.variance.of_le (by simp))
  have cA := continuousOn_spatial_smooth_jets (Lx := Lx) (Ly := Ly) hT A hA
  have cK := continuousOn_spatial_smooth_jets (Lx := Lx) (Ly := Ly) hT K (hd.mixedKernel.of_le (by simp))
  have cD := hj.jet p.continuous_density p.spatial_regular
  have cI (j : Fin 6) : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => (M (w.1,z))⁻¹) j w.2) S := by
    simpa only [Real.rpow_one] using p.continuousOn_classical_inverse_moment_jets hT hx hy perY hd hj 1 j
  have cR (j : Fin 6) : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => (Real.sqrt (M (w.1,z)))⁻¹) j w.2) S := by
    simpa only [← Real.sqrt_eq_rpow,Real.sqrt_inv] using
      p.continuousOn_classical_inverse_moment_jets hT hx hy perY hd hj (1/2) j
  have cP (j : Fin 6) : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => P (w.1,z)) j w.2) S := by
    have cp := continuousOn_spatial_product_jets A p.density (fun t _ => sA t) p.spatial_regular cA cD
    apply (continuousOn_spatial_product_jets (fun w => A w*p.density w) (fun w => (M w)⁻¹)
      (fun t ht => (sA t).mul (p.spatial_regular t ht)) sI cp cI j).congr
    intro w hw
    have he : (fun z => P (w.1,z)) = fun z => A (w.1,z)*p.density (w.1,z)*(M (w.1,z))⁻¹ := by
      funext z
      unfold P A M PeriodicLSVCoefficients.classicalPriceDensity PeriodicLSVCoefficients.classicalPriceVariance
      ring
    change spatialTestJet (fun z => P (w.1,z)) j w.2 = _
    rw [he]
  have cC (j : Fin 6) : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => C (w.1,z)) j w.2) S := by
    have ck := continuousOn_spatial_product_jets K p.density (fun t _ => sK t) p.spatial_regular cK cD
    apply (continuousOn_spatial_product_jets (fun w => K w*p.density w) (fun w => (Real.sqrt (M w))⁻¹)
      (fun t ht => (sK t).mul (p.spatial_regular t ht)) sR ck cR j).congr
    intro w hw
    have he : (fun z => C (w.1,z)) = fun z => K (w.1,z)*p.density (w.1,z)*(Real.sqrt (M (w.1,z)))⁻¹ := by
      funext z
      unfold C K M PeriodicLSVCoefficients.classicalMixedDensity
      ring
    change spatialTestJet (fun z => C (w.1,z)) j w.2 = _
    rw [he]
  refine ⟨(((cP 1).add (cP 0)).div_const 2).add (cC 2),?_⟩
  apply ((((cP 3).add (cP 1)).div_const 2).add (cC 4)).congr
  intro w hw
  let F := fun z => P (w.1,z)
  let G := fun z => C (w.1,z)
  have cp : ContDiff ℝ 2 F := (hc w.1 hw.1).1
  have cc : ContDiff ℝ 2 G := (hc w.1 hw.1).2.2.1
  have e : partialX (partialY G) w.2=partialY (partialX G) w.2 := by
    have hs := (cc.fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).differentiable (by norm_num) w.2
    have ex := hs.hasFDerivAt.clm_apply (hasFDerivAt_const ((0,1) : ℝ × ℝ) w.2)
    have ey := hs.hasFDerivAt.clm_apply (hasFDerivAt_const ((1,0) : ℝ × ℝ) w.2)
    change fderiv ℝ (fun z => fderiv ℝ G z (0,1)) w.2 (1,0)=
      fderiv ℝ (fun z => fderiv ℝ G z (1,0)) w.2 (0,1)
    rw [ex.fderiv,ey.fderiv]
    simpa using (cc.contDiffAt.isSymmSndFDerivAt (by norm_num)) (1,0) (0,1)
  have eq := (d w.1).classicalForward_flux_form (fun z => p.density (w.1,z))
    (p.spatial_regular w.1 hw.1) (p.positive w.1 hw.1)
    (by rw [perX w.1 hw.1,perY w.1 hw.1]; exact p.periodic w.1 hw.1) w.2
  let Y := partialY ((d w.1).classicalYCurrent (fun z => p.density (w.1,z))) w.2
  change partialX (fun z => J (w.1,z)) w.2+Y =
    (partialX (partialX F) w.2+partialX F w.2)/2+partialX (partialY G) w.2+Y at eq
  change partialX (fun z => J (w.1,z)) w.2 =
    (partialX (partialX F) w.2+partialX F w.2)/2+partialY (partialX G) w.2
  rw [← e]
  exact add_right_cancel eq

end ClassicalCalibratedPeriodicSolution
end LSV
