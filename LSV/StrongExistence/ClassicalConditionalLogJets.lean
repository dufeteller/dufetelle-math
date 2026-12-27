/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.SpatialC2JetLinearity
import LSV.StrongExistence.ClassicalConditionalLogTest

/-! Continuity of the spatial jets of the actual classical logarithmic
test, under C⁰ in time with values in C² in space. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace LSV

/-- Each of the six generator jets is jointly continuous for a classical
density with continuous first and second spatial Fréchet derivatives. -/
theorem ContinuousSpatialJet.jet {F : ℝ × (ℝ × ℝ) → ℝ} {T Lx Ly : ℝ}
    (h : ContinuousSpatialJet F T Lx Ly)
    (hF : ContinuousOn F (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z))) (j : Fin 6) :
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialTestJet (fun z => F (w.1,z)) j w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  have hc (v u : ℝ × ℝ) :
      ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
        spatialDirectionalPartial u (spatialDirectionalPartial v (fun z => F (w.1,z))) w.2) S := by
    have hh := (h.second.clm_apply (continuousOn_const (c := u))).clm_apply
      (continuousOn_const (c := v))
    apply hh.congr
    intro w hw
    let P := fun z => F (w.1,z)
    have hP : ContDiff ℝ 1 (fderiv ℝ P) :=
      (hs w.1 hw.1).fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)
    have hd := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w.2
      ((hP.differentiable (by norm_num) w.2).hasFDerivAt))
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L u) hd.fderiv
  fin_cases j
  · exact hF
  · exact h.partialX
  · exact h.partialY
  · exact hc (1,0) (1,0)
  · exact hc (1,0) (0,1)
  · exact hc (0,1) (0,1)

/-- The first directional score at a positive spatial slice. -/
theorem spatialDirectionalPartial_log (v : ℝ × ℝ) (F : ℝ × ℝ → ℝ)
    (hF : Differentiable ℝ F) (z : ℝ × ℝ) (hz : F z≠0) :
    spatialDirectionalPartial v (fun w => Real.log (F w)) z =
      spatialDirectionalPartial v F z/F z := by
  unfold spatialDirectionalPartial
  rw [((hF z).hasFDerivAt.log hz).fderiv,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- The second directional derivative of a logarithm uses exactly the
first and second spatial jets of its argument. -/
theorem spatialDirectionalPartial_twice_log (v u : ℝ × ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ 2 F) (hpos : ∀ z, F z≠0) (z : ℝ × ℝ) :
    spatialDirectionalPartial u (spatialDirectionalPartial v (fun w => Real.log (F w))) z =
      spatialDirectionalPartial u (spatialDirectionalPartial v F) z/F z-
        (spatialDirectionalPartial v F z/F z)*(spatialDirectionalPartial u F z/F z) := by
  have hd := hF.differentiable (by norm_num)
  have hc := (spatialDirectionalPartial_contDiff_one v F hF).differentiable (by norm_num)
  rw [show spatialDirectionalPartial v (fun w => Real.log (F w)) =
    fun w => spatialDirectionalPartial v F w/F w from
      funext (fun w => spatialDirectionalPartial_log v F hd w (hpos w))]
  have hi := (hasDerivAt_inv (hpos z)).hasFDerivAt.comp z (hd z).hasFDerivAt
  have hh := ((hc z).hasFDerivAt.mul hi).fderiv
  simp only [div_eq_mul_inv]
  change ((fderiv ℝ (spatialDirectionalPartial v F * ((fun x : ℝ => x⁻¹) ∘ F)) z) u) = _
  rw [hh]
  simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, spatialDirectionalPartial]
  field_simp [hpos z]
  ring

theorem continuousOn_spatial_log_jets {F : ℝ × (ℝ × ℝ) → ℝ} {T Lx Ly : ℝ}
    (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z)))
    (hp : ∀ t ∈ Icc 0 T, ∀ z, F (t,z)≠0)
    (hj : ∀ j : Fin 6, ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => F (w.1,z)) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (j : Fin 6) :
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => Real.log (F (w.1,z))) j w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  have cF : ContinuousOn F S := hj 0
  have hn (w : ℝ × (ℝ × ℝ)) (hw : w ∈ S) : F w≠0 := hp w.1 hw.1 w.2
  have hfirst (v : ℝ × ℝ) (hv : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialDirectionalPartial v (fun z => F (w.1,z)) w.2) S) :
      ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
        spatialDirectionalPartial v (fun z => Real.log (F (w.1,z))) w.2) S := by
    apply (hv.div cF hn).congr
    intro w hw
    exact spatialDirectionalPartial_log v _ ((hs w.1 hw.1).differentiable (by norm_num)) w.2 (hn w hw)
  have hsecond (v u : ℝ × ℝ)
      (hv : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialDirectionalPartial v (fun z => F (w.1,z)) w.2) S)
      (hu : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialDirectionalPartial u (fun z => F (w.1,z)) w.2) S)
      (hvu : ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
        spatialDirectionalPartial u (spatialDirectionalPartial v (fun z => F (w.1,z))) w.2) S) :
      ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialDirectionalPartial u
        (spatialDirectionalPartial v (fun z => Real.log (F (w.1,z)))) w.2) S := by
    apply ((hvu.div cF hn).sub ((hv.div cF hn).mul (hu.div cF hn))).congr
    intro w hw
    exact spatialDirectionalPartial_twice_log v u _ (hs w.1 hw.1) (hp w.1 hw.1) w.2
  fin_cases j
  · exact cF.log hn
  · exact hfirst (1,0) (hj 1)
  · exact hfirst (0,1) (hj 2)
  · exact hsecond (1,0) (1,0) (hj 1) (hj 1) (hj 3)
  · exact hsecond (1,0) (0,1) (hj 1) (hj 2) (hj 4)
  · exact hsecond (0,1) (0,1) (hj 2) (hj 2) (hj 5)

theorem partialX_price_lift (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    partialX (fun z : ℝ × ℝ => f z.1) = fun z => deriv f z.1 := by
  funext z
  have hh := (hf z.1).hasDerivAt.hasFDerivAt.comp z
    (hasFDerivAt_fst : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z)
  change fderiv ℝ (f ∘ Prod.fst) z (1,0)=deriv f z.1
  rw [hh.fderiv]
  simp

theorem partialY_price_lift (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    partialY (fun z : ℝ × ℝ => f z.1) = fun _ => 0 := by
  funext z
  have hh := (hf z.1).hasDerivAt.hasFDerivAt.comp z
    (hasFDerivAt_fst : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z)
  change fderiv ℝ (f ∘ Prod.fst) z (0,1)=0
  rw [hh.fderiv]
  simp

/-- The price marginal and both its price derivatives are obtained by
integrating the corresponding jets of the same classical density. -/
theorem continuousOn_marginal_lift_jets {T Lx Ly : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ Lx) (hy : 0 ≤ Ly)
    (F : ℝ × (ℝ × ℝ) → ℝ)
    (hs : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun z => F (t,z)))
    (hj : ∀ j : Fin 6, ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => F (w.1,z)) j w.2) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)))
    (j : Fin 6) :
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => marginal Ly (fun u => F (w.1,u)) z.1) j w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  let S := Icc (0:ℝ) T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)
  let R := Icc (0:ℝ) T ×ˢ Icc 0 Lx
  let c := fun w : ℝ × (ℝ × ℝ) => (w.1,w.2.1)
  have hc : Continuous c := continuous_fst.prodMk continuous_snd.fst
  have hmap : MapsTo c S R := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hJ (i : Fin 6) := continuousOn_marginal_cylinder hT hx hy
    (fun w => spatialTestJet (fun z => F (w.1,z)) i w.2)
    (hj i)
  have hr t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun x => marginal Ly (fun z => F (t,z)) x) :=
    marginal_contDiff_two Ly _ (hs t ht)
  have ha t (ht : t ∈ Icc 0 T) :
      deriv (fun x => marginal Ly (fun z => F (t,z)) x) = marginal Ly (partialX (fun z => F (t,z))) :=
    funext (fun x => (marginal_derivative_of_contDiff_one Ly _ ((hs t ht).of_le (by norm_num)) x).deriv)
  have hb t (ht : t ∈ Icc 0 T) :
      deriv (deriv (fun x => marginal Ly (fun z => F (t,z)) x)) =
        marginal Ly (partialX (partialX (fun z => F (t,z)))) := by
    rw [ha t ht]
    exact funext (fun x => (marginal_derivative_of_contDiff_one Ly _
      (spatialDirectionalPartial_contDiff_one (1,0) _ (hs t ht)) x).deriv)
  fin_cases j
  · exact (hJ 0).comp hc.continuousOn hmap
  · apply ((hJ 1).comp hc.continuousOn hmap).congr
    intro w hw
    change partialX (fun z => marginal Ly (fun u => F (w.1,u)) z.1) w.2 =
      marginal Ly (partialX (fun z => F (w.1,z))) w.2.1
    rw [partialX_price_lift _ ((hr w.1 hw.1).differentiable (by norm_num)),ha w.1 hw.1]
  · apply (@continuousOn_const _ _ _ _ S (0:ℝ)).congr
    intro w hw
    change partialY (fun z => marginal Ly (fun u => F (w.1,u)) z.1) w.2=0
    rw [partialY_price_lift _ ((hr w.1 hw.1).differentiable (by norm_num))]
  · apply ((hJ 3).comp hc.continuousOn hmap).congr
    intro w hw
    change partialX (partialX (fun z => marginal Ly (fun u => F (w.1,u)) z.1)) w.2 =
      marginal Ly (partialX (partialX (fun z => F (w.1,z)))) w.2.1
    have hh := (hr w.1 hw.1).deriv' (n := 1)
    rw [partialX_price_lift _ ((hr w.1 hw.1).differentiable (by norm_num)),
      partialX_price_lift _ (hh.differentiable (by norm_num)),hb w.1 hw.1]
  · apply (@continuousOn_const _ _ _ _ S (0:ℝ)).congr
    intro w hw
    change partialY (partialX (fun z => marginal Ly (fun u => F (w.1,u)) z.1)) w.2=0
    have hh := (hr w.1 hw.1).deriv' (n := 1)
    rw [partialX_price_lift _ ((hr w.1 hw.1).differentiable (by norm_num)),
      partialY_price_lift _ (hh.differentiable (by norm_num))]
  · apply (@continuousOn_const _ _ _ _ S (0:ℝ)).congr
    intro w hw
    change partialY (partialY (fun z => marginal Ly (fun u => F (w.1,u)) z.1)) w.2=0
    rw [partialY_price_lift _ ((hr w.1 hw.1).differentiable (by norm_num))]
    simp [partialY]

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)

/-- The two price derivatives of the comparator's marginal are
obtained by integrating the corresponding jets of the same density. -/
theorem continuousOn_price_lift_jets (hT : 0 ≤ T) (hx : 0 ≤ Lx) (hy : 0 ≤ Ly)
    (hj : ContinuousSpatialJet p.density T Lx Ly) (j : Fin 6) :
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) =>
      spatialTestJet (fun z => p.price (w.1,z.1)) j w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
  continuousOn_marginal_lift_jets hT hx hy p.density p.spatial_regular
    (hj.jet p.continuous_density p.spatial_regular) j

theorem continuousOn_conditionalLog_jets (hT : 0 ≤ T) (hx : 0 ≤ Lx) (hy : 0 < Ly)
    (hj : ContinuousSpatialJet p.density T Lx Ly) (j : Fin 6) :
    ContinuousOn (fun w : ℝ × (ℝ × ℝ) => spatialTestJet (fun z => p.conditionalLog (w.1,z)) j w.2)
      (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) := by
  let q := fun w : ℝ × (ℝ × ℝ) => p.price (w.1,w.2.1)
  have hq t (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (fun z => q (t,z)) :=
    (marginal_contDiff_two Ly _ (p.spatial_regular t ht)).comp contDiff_fst
  have hqn t (ht : t ∈ Icc 0 T) z : q (t,z)≠0 := (p.price_pos hy t ht z.1).ne'
  have hpn t (ht : t ∈ Icc 0 T) z : p.density (t,z)≠0 := (p.positive t ht z).ne'
  have hlogP := continuousOn_spatial_log_jets p.spatial_regular hpn
    (hj.jet p.continuous_density p.spatial_regular) j
  have hlogQ := continuousOn_spatial_log_jets hq hqn (p.continuousOn_price_lift_jets hT hx hy.le hj) j
  apply (hlogP.sub hlogQ).congr
  intro w hw
  let U := fun z => Real.log (p.density (w.1,z))
  let V := fun z => Real.log (q (w.1,z))
  have cu : ContDiff ℝ 2 U := (p.spatial_regular w.1 hw.1).log (hpn w.1 hw.1)
  have cv : ContDiff ℝ 2 V := (hq w.1 hw.1).log (hqn w.1 hw.1)
  change spatialTestJet (fun z => U z-V z) j w.2 = spatialTestJet U j w.2-spatialTestJet V j w.2
  rw [show (fun z => U z-V z) = (fun z => U z+(-1:ℝ)*V z) from funext (fun z => by ring),
    spatialTestJet_c2_add _ _ cu (contDiff_const.mul cv),spatialTestJet_c2_const_mul _ _ cv]
  ring

end ClassicalCalibratedPeriodicSolution

end LSV
