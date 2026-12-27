/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicPathLift
import LSV.StrongExistence.JointTwoDriverRealization
import LSV.StrongExistence.FixedMomentPlanarLawUniqueness

/-! A coordinate SDE on the torus, expressed through additive circle
increments, is equivalent to the corresponding equation for its lift. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

namespace LSV

/-- Borel periodic coefficients represented on the rectangular torus. -/
structure TorusTwoDriverCoefficients (Lx Ly : ℝ) where
  drift : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ
  diffusion₁ : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ
  diffusion₂ : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ
  drift_measurable : Measurable drift
  diffusion₁_measurable : Measurable diffusion₁
  diffusion₂_measurable : Measurable diffusion₂

/-- Pointwise projection onto the rectangular torus. -/
def rectangularTorusPoint (Lx Ly : ℝ) (z : ℝ × ℝ) : AddCircle Lx × AddCircle Ly :=
  ((z.1 : AddCircle Lx),(z.2 : AddCircle Ly))

@[fun_prop]
theorem rectangularTorusPoint_continuous (Lx Ly : ℝ) :
    Continuous (rectangularTorusPoint Lx Ly) :=
  ((AddCircle.continuous_mk' Lx).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' Ly).comp continuous_snd)

theorem torusPathProjection_apply {T : ℝ} (Lx Ly : ℝ) (P : VectorPath T) (t : Icc (0 : ℝ) T) :
    torusPathProjection Lx Ly P t = rectangularTorusPoint Lx Ly (P t) := rfl

/-- Pull the periodic coefficients back to Euclidean space. -/
def TorusTwoDriverCoefficients.lift {Lx Ly : ℝ} (c : TorusTwoDriverCoefficients Lx Ly) :
    TwoDriverScalarCoefficients where
  drift := fun z => c.drift (z.1,rectangularTorusPoint Lx Ly z.2)
  diffusion₁ := fun z => c.diffusion₁ (z.1,rectangularTorusPoint Lx Ly z.2)
  diffusion₂ := fun z => c.diffusion₂ (z.1,rectangularTorusPoint Lx Ly z.2)
  drift_measurable := c.drift_measurable.comp
    (measurable_fst.prodMk ((rectangularTorusPoint_continuous Lx Ly).measurable.comp measurable_snd))
  diffusion₁_measurable := c.diffusion₁_measurable.comp
    (measurable_fst.prodMk ((rectangularTorusPoint_continuous Lx Ly).measurable.comp measurable_snd))
  diffusion₂_measurable := c.diffusion₂_measurable.comp
    (measurable_fst.prodMk ((rectangularTorusPoint_continuous Lx Ly).measurable.comp measurable_snd))

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The periodic SDE identity uses addition and real increments reduced
modulo the period, with both Itô integrals on the given basis. -/
def HasTorusTwoDriverCoordinate (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    {Lx Ly L : ℝ} (c : TorusTwoDriverCoefficients Lx Ly) (i : AddCircle Lx × AddCircle Ly → AddCircle L)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly))
    (U V : Icc (0 : ℝ) d.T → Ω → ℝ) : Prop :=
  ∃ J K : Ω → C(Icc (0 : ℝ) d.T, ℝ),
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ U
      (d.progressiveRealExtension hT (fun t ξ => c.diffusion₁ (t.val,X ξ t))) J ∧
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ V
      (d.progressiveRealExtension hT (fun t ξ => c.diffusion₂ (t.val,X ξ t))) K ∧
    ∀ᵐ ξ ∂μ, ∀ t,
      i (X ξ t) = i (X ξ ⟨0,le_rfl,hT⟩) + ((J ξ t+K ξ t +
        ∫ s in Ioc 0 t.val,c.drift (s,X ξ (scalarTimeClamp d.T hT s))) : AddCircle L)

set_option maxHeartbeats 3200000 in
/-- Lifting a torus equation identifies the original integrals and recovers
the real equality from the equal circular projections and initial values. -/
theorem HasTorusTwoDriverCoordinate.to_planar_lift
    {Lx Ly L : ℝ} (c : TorusTwoDriverCoefficients Lx Ly)
    (i : AddCircle Lx × AddCircle Ly → AddCircle L)
    (j : ℝ × ℝ → ℝ) (hj : Continuous j)
    (hi : ∀ z, i (rectangularTorusPoint Lx Ly z) = (j z : AddCircle L))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {X : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)}
    (P : Ω → VectorPath d.T) (hP : ∀ w, torusPathProjection Lx Ly (P w) = X w)
    {U V : Icc (0 : ℝ) d.T → Ω → ℝ}
    (h : d.HasTorusTwoDriverCoordinate hT.le c i μ ℱ X U V)
    (hD : ∀ S : VectorPath d.T, IntegrableOn
      (fun s => c.lift.drift (s,S (scalarTimeClamp d.T hT.le s))) (Ioc 0 d.T)) :
    d.HasTwoDriverCoordinate hT.le c.lift j μ ℱ P U V := by
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have he (ξ : Ω) (t : Icc (0 : ℝ) d.T) :
      rectangularTorusPoint Lx Ly (P ξ t) = X ξ t :=
    congrArg (fun z : C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly) => z t) (hP ξ)
  obtain ⟨J,K,hJ,hK,hEq⟩ := h
  refine ⟨J,K,?_,?_,?_⟩
  · simpa only [TorusTwoDriverCoefficients.lift,he] using hJ
  · simpa only [TorusTwoDriverCoefficients.lift,he] using hK
  filter_upwards [hEq,hJ.initial_zero,hK.initial_zero] with ξ hEq hJ₀ hK₀ t
  let F : C(Icc (0 : ℝ) d.T, ℝ) := ⟨fun u => j (P ξ u), hj.comp (P ξ).continuous⟩
  have hDc : Continuous (fun t : Icc (0 : ℝ) d.T =>
      planarPathCoefficientIntegral c.lift.drift d.T hT.le t.val (P ξ)) := by
    have hd := (hD (P ξ)).congr_set_ae (Ioc_ae_eq_Icc (μ := volume)).symm
    exact (intervalIntegral.continuousOn_primitive hd).domRestrict
  let G : C(Icc (0 : ℝ) d.T, ℝ) :=
    ⟨fun t => F t₀ + (J ξ t+K ξ t) + planarPathCoefficientIntegral c.lift.drift d.T hT.le t.val (P ξ),
      (continuous_const.add ((J ξ).continuous.add (K ξ).continuous)).add hDc⟩
  have hFG : F = G := by
    apply circlePathLift_unique (L := L) hT F G
    · ext u : 1
      change ((j (P ξ u)) : AddCircle L) = (↑(F t₀ + (J ξ u+K ξ u) + _ ) : AddCircle L)
      have hs (t : Icc (0 : ℝ) d.T) : (j (P ξ t) : AddCircle L) = i (X ξ t) := by
        rw [← hi,he]
      rw [show F t₀ + (J ξ u+K ξ u) + planarPathCoefficientIntegral c.lift.drift d.T hT.le u.val (P ξ) =
          F t₀ + ((J ξ u+K ξ u) + planarPathCoefficientIntegral c.lift.drift d.T hT.le u.val (P ξ)) by ring,
        AddCircle.coe_add,hs,show (↑(F t₀) : AddCircle L) = i (X ξ t₀) from hs t₀]
      simpa only [planarPathCoefficientIntegral,TorusTwoDriverCoefficients.lift,he,t₀,← AddCircle.coe_add] using hEq u
    · change _ = _ + (J ξ t₀+K ξ t₀) + planarPathCoefficientIntegral c.lift.drift d.T hT.le t₀.val (P ξ)
      rw [show t₀ = ⊥ from rfl, hJ₀,hK₀]
      simp [planarPathCoefficientIntegral]
      rfl
  exact congrArg (fun z : C(Icc (0 : ℝ) d.T, ℝ) => z t) hFG

/-- Project any Euclidean solution of the lifted coefficients back to the
torus while keeping both driving Brownian motions and integrals. -/
theorem HasTwoDriverCoordinate.to_torus
    {Lx Ly L : ℝ} (c : TorusTwoDriverCoefficients Lx Ly)
    (i : AddCircle Lx × AddCircle Ly → AddCircle L) (j : ℝ × ℝ → ℝ)
    (hi : ∀ z, i (rectangularTorusPoint Lx Ly z) = (j z : AddCircle L))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {P : Ω → VectorPath d.T} {U V : Icc (0 : ℝ) d.T → Ω → ℝ}
    (h : d.HasTwoDriverCoordinate hT.le c.lift j μ ℱ P U V) :
    d.HasTorusTwoDriverCoordinate hT.le c i μ ℱ (torusPathProjection Lx Ly ∘ P) U V := by
  obtain ⟨J,K,hJ,hK,hEq⟩ := h
  refine ⟨J,K,hJ,hK,?_⟩
  filter_upwards [hEq] with ξ hEq t
  have he := congrArg (fun z : ℝ => (z : AddCircle L)) (hEq t)
  simpa only [Function.comp_apply,torusPathProjection_apply,hi, ← AddCircle.coe_add,
    planarPathCoefficientIntegral,TorusTwoDriverCoefficients.lift,add_assoc] using he

end OriginalLSVCoefficientValues
end LSV
