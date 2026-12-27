/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Bridge
import LSV.StrongExistence.PeriodicWeakClassicalTests
import LSV.StrongExistence.PeriodicCalibratedCurrentPairing

/-! Continuity in the real density space for the periodic divergence
equation with (L^2) gradients and currents. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal ContDiff Topology

noncomputable section

namespace LSV

/-- An initial real density in physical (L^2) has its own complex
representative in the normalized rectangle space. -/
theorem rectangle_initial_representative {Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (p₀ : ℝ × ℝ → ℝ) (hp : MemLp p₀ 2 (rectangleMeasure Lx Ly)) :
    ∃ U₀ : RectangleState Lx Ly, ∀ᵐ z ∂rectangleMeasure Lx Ly, U₀ z=(p₀ z:ℂ) := by
  let c := ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹
  have hc : c≠0 := by dsimp [c]; positivity
  have hν : (cellMeasure Lx).prod (cellMeasure Ly) = c • rectangleMeasure Lx Ly :=
    normalized_rectangle_measure Lx Ly
  have h : MemLp (fun z => (p₀ z:ℂ)) 2 ((cellMeasure Lx).prod (cellMeasure Ly)) := by
    rw [hν]
    exact hp.ofReal.smul_measure (by dsimp [c]; finiteness)
  refine ⟨h.toLp _,?_⟩
  rw [← Measure.ae_ennreal_smul_measure_iff hc,← hν]
  exact h.coeFn_toLp

/-- A periodic energy solution has a continuous real (L^2) representative
with the actual initial density. No Fisher estimate is used in this
continuity or trace argument. -/
theorem periodic_energy_density_continuous {T Lx Ly : ℝ} (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (p Gx Gy Jx Jy : ℝ × (ℝ × ℝ) → ℝ) (p₀ : ℝ × ℝ → ℝ)
    (hp : MemLp p 2 (activeRectMeasure T Lx Ly)) (h₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
    (hX : MemLp Gx 2 (activeRectMeasure T Lx Ly)) (hY : MemLp Gy 2 (activeRectMeasure T Lx Ly))
    (hJx : MemLp Jx 2 (activeRectMeasure T Lx Ly)) (hJy : MemLp Jy 2 (activeRectMeasure T Lx Ly))
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p Gx (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p Gy (0,1))
    (hw : TestsRealDivergenceFrom T Lx Ly p Jx Jy p₀) :
    ∃ U : ℝ → Lp ℝ 2 ((cellMeasure Lx).prod (cellMeasure Ly)), ContinuousOn U (Icc 0 T) ∧
      (∀ᵐ z ∂rectangleMeasure Lx Ly, U 0 z=p₀ z) ∧
      ∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, U t z=p (t,z) := by
  obtain ⟨P,_,hP⟩ := exists_rectangle_representative hx hy p hp
  obtain ⟨X,iX,rX⟩ := exists_rectangle_representative hx hy Gx hX
  obtain ⟨Y,iY,rY⟩ := exists_rectangle_representative hx hy Gy hY
  obtain ⟨J,iJ,rJ⟩ := exists_rectangle_representative hx hy Jx hJx
  obtain ⟨K,iK,rK⟩ := exists_rectangle_representative hx hy Jy hJy
  obtain ⟨P₀,r₀⟩ := rectangle_initial_representative hx hy p₀ h₀
  have hgrad := real_gradients_to_rectangle hx hy P X Y p Gx Gy hP rX rY hwx hwy
  have heq := real_divergence_to_rectangle_from hx hy P J K p Jx Jy P₀ p₀ r₀ hP rJ rK hw
    (hJx.integrable (by norm_num)) (hJy.integrable (by norm_num))
  obtain ⟨W,hW,hW₀,he⟩ := rectangle_continuous_representative hT hx hy P X Y J K P₀
    iX iY iJ iK hgrad heq
  let C := (cellMeasure Lx).prod (cellMeasure Ly)
  let A := Complex.reCLM.compLpL 2 C
  have hrep (P : RectangleState Lx Ly) :
      ∀ᵐ z ∂rectangleMeasure Lx Ly, A P z=(P z).re := by
    have hc : ENNReal.ofReal Lx⁻¹*ENNReal.ofReal Ly⁻¹≠0 := by positivity
    rw [← Measure.ae_ennreal_smul_measure_iff hc,← normalized_rectangle_measure]
    exact Complex.reCLM.coeFn_compLpL P
  refine ⟨A ∘ W,A.continuous.comp_continuousOn hW,?_,?_⟩
  · filter_upwards [hrep P₀,r₀] with z hA hz
    change A (W 0) z=p₀ z
    rw [hW₀,hA,hz,Complex.ofReal_re]
  · filter_upwards [he,hP] with t ht ht'
    filter_upwards [hrep (P t),ht'] with z hA hz
    change A (W t) z=p (t,z)
    rw [ht,hA,hz,Complex.ofReal_re]

/-- The weak second-order equation gives the first-order energy
equation with the genuine initial moment of the law. -/
theorem TestsPeriodicForward.to_real_divergence_from {T Lx Ly : ℝ} (hx : 0 < Lx) (hy : 0 < Ly)
    (p P X C Y H Z D : ℝ × (ℝ × ℝ) → ℝ) (p₀ : ℝ × ℝ → ℝ)
    (ip : Integrable p (activeRectMeasure T Lx Ly)) (ip₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (np : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p) (np₀ : 0 ≤ᵐ[rectangleMeasure Lx Ly] p₀)
    (hP : HasPeriodicSpaceTimeWeakDerivative T Lx Ly P X (1,0))
    (hC : HasPeriodicSpaceTimeWeakDerivative T Lx Ly C Y (0,1))
    (hH : HasPeriodicSpaceTimeWeakDerivative T Lx Ly H Z (0,1))
    (hD : Integrable D (activeRectMeasure T Lx Ly))
    (hw : TestsPeriodicForward T Lx Ly p p₀ (periodicGeneratorJetFluxes P C H D))
    (law : ℝ → ProbabilityMeasure (UnitAddTorus (Fin 2))) (hl : ContinuousOn law (Icc 0 T))
    (hμ : ∀ᵐ t ∂activeTimeMeasure T,
      (law t : Measure _) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p (t,z)))).map (normalizedTorusPoint Lx Ly))
    (h₀ : (law 0 : Measure _) =
      ((rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p₀ z))).map (normalizedTorusPoint Lx Ly)) :
    TestsRealDivergenceFrom T Lx Ly p (fun w => X w+P w+2*Y w) (fun w => Z w-2*D w) p₀ := by
  intro ψ hψ hper
  obtain ⟨f,hf⟩ := periodic_test_descends Lx Ly hx hy ψ hψ.continuous hper
  let m := fun t => ∫ z, f z ∂(law t : Measure _)
  let μ := activeTimeMeasure T
  let ν := rectangleMeasure Lx Ly
  let j := fun w => X w+P w+2*Y w
  let k := fun w => Z w-2*D w
  have he : ∀ᵐ t ∂μ, m t=physicalPair Lx Ly (fun z => p (t,z)) ψ := by
    filter_upwards [hμ,ip.aestronglyMeasurable.prodMk_left,Measure.ae_ae_of_ae_prod np] with t hl hp hn
    exact torus_density_moment _ hp.aemeasurable hn _ hl ψ f hf
  refine ⟨m,(ProbabilityMeasure.continuous_integral_continuousMap f).comp_continuousOn hl,
    torus_density_moment _ ip₀.aemeasurable np₀ _ h₀ ψ f hf,he,?_⟩
  intro β hs
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport β.property.2 β.property.1 (by simp)
  have hβ (t : ℝ) := (β.property.1.differentiable (by simp) t).hasDerivAt
  have hβ' := β.property.1.continuous_deriv (by simp)
  have ez (t : ℝ) (ht : t∉Ioo 0 T) : β t=0 :=
    Function.notMem_support.mp (fun h => ht (hs (subset_tsupport _ h)))
  have ht := hw ψ hψ hper β (deriv (β : ℝ → ℝ)) K hK hβ' hβ (ez T (by simp))
  have hb := periodic_calibrated_current_pairing hx hy P X C Y H Z D (fun w => ψ w.2)
    β β.property.1.continuous hP hC hH hD (fun _ _ => hψ.of_le (by simp)) (fun _ _ => hper)
    (fun s => ((spatialTestJet_smooth ψ hψ s).continuous.comp continuous_snd).continuousOn)
  dsimp only [periodicForwardPairing] at ht
  change _+(∑ s : Fin 6, ∫ w, (β w.1*spatialTestJet ψ s w.2)*
    periodicGeneratorJetFluxes P C H D s w ∂activeRectMeasure T Lx Ly)+_ = 0 at ht
  rw [hb] at ht
  have ep : (∫ w, deriv (β : ℝ → ℝ) w.1*ψ w.2*p w ∂activeRectMeasure T Lx Ly) =
      ∫ t, m t*deriv (β : ℝ → ℝ) t ∂μ := by
    have hi : Integrable (fun w : ℝ × (ℝ × ℝ) => deriv (β : ℝ → ℝ) w.1*ψ w.2*p w)
        (activeRectMeasure T Lx Ly) :=
      integrable_cylinder_continuousOn_mul ((hβ'.comp continuous_fst).mul
        (hψ.continuous.comp continuous_snd)).continuousOn ip
    refine (integral_prod _ hi).trans (integral_congr_ae ?_)
    filter_upwards [he] with t ht
    change (∫ z, deriv (β : ℝ → ℝ) t*ψ z*p (t,z) ∂ν)=m t*deriv (β : ℝ → ℝ) t
    have hh : (∫ z, deriv (β : ℝ → ℝ) t*ψ z*p (t,z) ∂ν)=
        ∫ z, deriv (β : ℝ → ℝ) t*(p (t,z)*ψ z) ∂ν :=
      integral_congr_ae (ae_of_all _ (fun z => by ring))
    rw [hh,integral_const_mul]
    change deriv (β : ℝ → ℝ) t*physicalPair Lx Ly (fun z => p (t,z)) ψ=_
    rw [← ht]
    ring
  have eJ : (∫ w, (β w.1*partialX ψ w.2)*((X w+P w)/2+Y w)+
        (β w.1*partialY ψ w.2)*(Z w/2-D w) ∂activeRectMeasure T Lx Ly) =
      ∫ t, ((physicalPair Lx Ly (fun z => j (t,z)) (partialX ψ)+
        physicalPair Lx Ly (fun z => k (t,z)) (partialY ψ))/2)*β t ∂μ := by
    have ij : Integrable j (activeRectMeasure T Lx Ly) :=
      (hP.2.1.add hP.1).add (hC.2.1.const_mul 2)
    have ik : Integrable k (activeRectMeasure T Lx Ly) := hH.2.1.sub (hD.const_mul 2)
    have ix : Integrable (fun w : ℝ × (ℝ × ℝ) => β w.1/2*(j w*partialX ψ w.2))
        (activeRectMeasure T Lx Ly) := by
      have hh := integrable_cylinder_continuousOn_mul ((β.property.1.continuous.comp continuous_fst).div_const 2 |>.mul
        ((smooth_partialX _ hψ).continuous.comp continuous_snd)).continuousOn ij
      exact hh.congr (ae_of_all _ (fun _ => by dsimp only [Pi.mul_apply,Function.comp_apply]; ring))
    have iy : Integrable (fun w : ℝ × (ℝ × ℝ) => β w.1/2*(k w*partialY ψ w.2))
        (activeRectMeasure T Lx Ly) := by
      have hh := integrable_cylinder_continuousOn_mul ((β.property.1.continuous.comp continuous_fst).div_const 2 |>.mul
        ((smooth_partialY _ hψ).continuous.comp continuous_snd)).continuousOn ik
      exact hh.congr (ae_of_all _ (fun _ => by dsimp only [Pi.mul_apply,Function.comp_apply]; ring))
    have hh := integral_congr_ae (ae_of_all (activeRectMeasure T Lx Ly) (fun w =>
      show (β w.1*partialX ψ w.2)*((X w+P w)/2+Y w)+
        (β w.1*partialY ψ w.2)*(Z w/2-D w) =
        β w.1/2*(j w*partialX ψ w.2)+β w.1/2*(k w*partialY ψ w.2) by dsimp [j,k]; ring))
    rw [hh]
    refine (integral_prod _ (ix.add iy)).trans (integral_congr_ae ?_)
    filter_upwards [ix.prod_right_ae,iy.prod_right_ae] with t ix iy
    change (∫ z, β t/2*(j (t,z)*partialX ψ z)+β t/2*(k (t,z)*partialY ψ z) ∂ν) = _
    rw [integral_add ix iy,integral_const_mul,integral_const_mul]
    unfold physicalPair
    ring
  have e₀ : (∫ z, β 0*ψ z*p₀ z ∂ν)=0 := by rw [ez 0 (by simp)]; simp
  change (∫ w, deriv (β : ℝ → ℝ) w.1*ψ w.2*p w ∂activeRectMeasure T Lx Ly) -
    (∫ w, (β w.1*partialX ψ w.2)*((X w+P w)/2+Y w)+
      (β w.1*partialY ψ w.2)*(Z w/2-D w) ∂activeRectMeasure T Lx Ly)+
    (∫ z, β 0*ψ z*p₀ z ∂ν)=0 at ht
  rw [ep,eJ,e₀] at ht
  let Q := fun t => (physicalPair Lx Ly (fun z => j (t,z)) (partialX ψ)+
    physicalPair Lx Ly (fun z => k (t,z)) (partialY ψ))
  change -(∫ t, m t*deriv (β : ℝ → ℝ) t ∂μ)=∫ t, (-Q t/2)*β t ∂μ
  have hn : (∫ t, (-Q t/2)*β t ∂μ)=-(∫ t, (Q t/2)*β t ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by dsimp only; ring)
  rw [hn]
  change (∫ t, m t*deriv (β : ℝ → ℝ) t ∂μ)-(∫ t, Q t/2*β t ∂μ)+0=0 at ht
  linarith

end LSV
