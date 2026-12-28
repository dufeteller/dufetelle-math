/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakHilbertPricePrimitive
import Foundations.Analysis.WeightedPriceSobolevBand
import Foundations.Analysis.WeightedPriceTestDifference

/-! Weighted price Sobolev traces with Hilbert-valued fibres. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)

local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "B" => (Lp H 2 μ : Type _)
local notation "R" => (Lp ℝ 2 μ : Type)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private noncomputable def hilbertWeakPricePair (a : H) : (B × B) →L[ℝ] (R × R) :=
  let L := (innerSL ℝ a).compLpL 2 μ
  (L.comp (ContinuousLinearMap.fst ℝ B B)).prod (L.comp (ContinuousLinearMap.snd ℝ B B))

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The state and derivative satisfy the scalar weighted weak derivative relation
against each Hilbert direction. -/
noncomputable def weightedHilbertPriceSobolevGraph : Submodule ℝ (B × B) :=
  ⨅ a : H, (weightedPriceSobolevGraph hw hp).comap (hilbertWeakPricePair (w := w) a).toLinearMap

/-- The weighted scalar weak price graph is closed since each compact
weak test defines two continuous functionals on the weighted pivot. -/
theorem isClosed_weightedPriceSobolevGraph :
    IsClosed (weightedPriceSobolevGraph hw hp : Set (R × R)) := by
  let admissible := {φ : ℝ → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  have he : (weightedPriceSobolevGraph hw hp : Set (R × R)) =
      ⋂ φ : admissible, {u | (∫ x, u.2 x*φ.val x) = -(∫ x, u.1 x*deriv φ.val x)} := by
    ext u
    constructor
    · intro hu
      exact Set.mem_iInter.mpr fun φ => hu φ.val φ.property.1 φ.property.2
    · intro hu φ hφ hφC
      exact Set.mem_iInter.mp hu ⟨φ,hφ,hφC⟩
  rw [he]
  apply isClosed_iInter
  intro φ
  obtain ⟨L,hL⟩ := exists_weightedPriceTestPairing hw hp φ.property.1.continuous φ.property.2
  obtain ⟨K,hK⟩ := exists_weightedPriceTestPairing hw hp
    (φ.property.1.continuous_deriv (by norm_num)) φ.property.2.deriv
  have h : {u : R × R | (∫ x, u.2 x*φ.val x) = -(∫ x, u.1 x*deriv φ.val x)} =
      {u : R × R | L u.2 = -K u.1} := by
    ext u
    simp only [Set.mem_ofPred_eq,hL,hK]
  rw [h]
  exact isClosed_eq (L.continuous.comp continuous_snd) (K.continuous.comp continuous_fst).neg

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The Hilbert-valued graph is the closed intersection of the inverse images
of the scalar weak price graph. -/
theorem isClosed_weightedHilbertPriceSobolevGraph :
    IsClosed (weightedHilbertPriceSobolevGraph (H := H) hw hp : Set (B × B)) := by
  have he : (weightedHilbertPriceSobolevGraph (H := H) hw hp : Set (B × B)) =
      ⋂ a : H, (hilbertWeakPricePair (w := w) a) ⁻¹' (weightedPriceSobolevGraph hw hp : Set (R × R)) := by
    ext u
    simp only [weightedHilbertPriceSobolevGraph,SetLike.mem_coe,Submodule.mem_iInf,Set.mem_iInter,Set.mem_preimage]
    rfl
  rw [he]
  exact isClosed_iInter fun a => (isClosed_weightedPriceSobolevGraph hw hp).preimage
    (hilbertWeakPricePair (w := w) a).continuous

local notation "X" => (weightedHilbertPriceSobolevGraph (H := H) hw hp : Type _)

include hw hp in
private theorem hilbertPriceBand_nullSets : volume ≪ μ :=
  withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')

omit [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
include hw hp in
private theorem locallyIntegrable_weightedHilbertPrice (f : B) : LocallyIntegrable f volume := by
  have h : LocallyIntegrable (fun x => ‖f x‖) volume :=
    locallyIntegrable_of_memLp_priceDensity hw hp (Lp.memLp f).norm
  exact h.mono_enorm ((Lp.aestronglyMeasurable f).mono_ac (hilbertPriceBand_nullSets hw hp))
    (ae_of_all _ fun x => by rw [Real.enorm_of_nonneg (norm_nonneg (f x)),ofReal_norm])

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The graph identities are the original Hilbert-valued fields tested against scalar
compactly supported functions and fixed fibre directions. -/
theorem weightedHilbertPriceSobolevGraph_weakTest (u : X) (a : H) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, ⟪a,u.val.2 x⟫_ℝ*φ x) = -(∫ x, ⟪a,u.val.1 x⟫_ℝ*deriv φ x) := by
  let L := (innerSL ℝ a).compLpL 2 μ
  have h : (L u.val.1,L u.val.2) ∈ weightedPriceSobolevGraph hw hp :=
    (Submodule.mem_iInf _).mp u.property a
  have hAE (v : B) : L v =ᵐ[volume] fun x => ⟪a,v x⟫_ℝ :=
    (hilbertPriceBand_nullSets hw hp).ae_eq ((innerSL ℝ a).coeFn_compLpL v)
  exact (integral_congr_ae ((hAE u.val.2).symm.mono fun x hx => congrArg (·*φ x) hx)).trans
    ((h φ hφ hφC).trans (congrArg Neg.neg
      (integral_congr_ae ((hAE u.val.1).mono fun x hx => congrArg (·*deriv φ x) hx))))

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The weak Hilbert tests also suffice for membership of the weighted graph. -/
theorem mem_weightedHilbertPriceSobolevGraph_of_weakTests (u v : B)
    (h : ∀ (a : H) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,v x⟫_ℝ*φ x) = -(∫ x, ⟪a,u x⟫_ℝ*deriv φ x)) :
    (u,v) ∈ weightedHilbertPriceSobolevGraph hw hp := by
  apply (Submodule.mem_iInf _).mpr
  intro a
  let L := (innerSL ℝ a).compLpL 2 μ
  change (L u,L v) ∈ weightedPriceSobolevGraph hw hp
  intro φ hφ hφC
  have hAE (w' : B) : L w' =ᵐ[volume] fun x => ⟪a,w' x⟫_ℝ :=
    (hilbertPriceBand_nullSets hw hp).ae_eq ((innerSL ℝ a).coeFn_compLpL w')
  exact (integral_congr_ae ((hAE v).mono fun x hx => congrArg (·*φ x) hx)).trans
    ((h a φ hφ hφC).trans (congrArg Neg.neg
      (integral_congr_ae ((hAE u).symm.mono fun x hx => congrArg (·*deriv φ x) hx))))

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
include hw in
private theorem weightedHilbertPrice_restrict_bound (a b : ℝ) (hb : 0 < b)
    (hB : ∀ x ∈ Ioc a (a+1), b ≤ w x) (v : B) :
    MemLp (fun x => v x) 2 (volume.restrict (Ioc a (a+1))) ∧
      Real.sqrt (∫ x in a..(a+1), ‖v x‖^2) ≤ (Real.sqrt b)⁻¹*‖v‖ := by
  let β := (ENNReal.ofReal b)⁻¹
  let ν := volume.restrict (Ioc a (a+1))
  have hβ : β ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hb).ne'
  have hν : ν ≤ β • μ := restrict_le_smul_priceDensity hw.measurable measurableSet_Ioc hb hB
  let L := Lp.LpToLpOfMeasureLeSMul (E := H) (p := 2) hβ hν
  have he := Lp.coeFn_LpToLpOfMeasureLeSMul hβ hν v
  have hi : ‖L v‖^2 = ∫ x, ‖v x‖^2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (he.mono fun x hx => by
      change ⟪L v x,L v x⟫_ℝ = ‖v x‖^2
      rw [hx,real_inner_self_eq_norm_sq])
  refine ⟨(Lp.memLp (L v)).ae_eq he,?_⟩
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+1),← hi,Real.sqrt_sq (norm_nonneg (L v))]
  have hn := Lp.norm_LpToLpOfMeasureLeSMul_le (E := H) (p := 2) hβ hν
  refine (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hn.trans_eq ?_) (norm_nonneg v))
  change (ENNReal.ofReal b)⁻¹.toReal ^ ((1 : ℝ≥0∞)/2).toReal = (Real.sqrt b)⁻¹
  rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hb.le,← Real.sqrt_eq_rpow,Real.sqrt_inv]

/-- The continuous band restriction of the Hilbert-valued price Sobolev state
has a uniform norm bound from the price weight floor. -/
theorem exists_weightedHilbertPriceSobolevBandOperator (a b : ℝ) (hb : 0 < b)
    (hB : ∀ x ∈ Ioc a (a+1), b ≤ w x) :
    ∃ L : X →L[ℝ] C(Icc a (a+1),H), ‖L‖ ≤ 2*(Real.sqrt b)⁻¹ ∧
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc a (a+1), L u ⟨x,hx⟩ = u.val.1 x := by
  have hE (u : X) := exists_weakHilbert_unitIntervalBound (fun x => u.val.1 x) (fun x => u.val.2 x)
    (locallyIntegrable_weightedHilbertPrice hw hp u.val.1) (locallyIntegrable_weightedHilbertPrice hw hp u.val.2)
    (weightedHilbertPriceSobolevGraph_weakTest hw hp u)
  let F (u : X) := (hE u).choose
  have hF (u : X) := (hE u).choose_spec
  have hCont (u : X) : Continuous (F u) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hI : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    have he := ((hF u).2.1 (x-1) (x+1)).continuousOn
    rw [uIcc_of_le (by linarith)] at he
    exact he.continuousAt hI
  have hadd (u v : X) : F (u+v) = fun t => F u t+F v t := by
    apply ((hCont (u+v)).ae_eq_iff_eq volume ((hCont u).add (hCont v))).mp
    filter_upwards [(hF (u+v)).1,(hF u).1,(hF v).1,
      (hilbertPriceBand_nullSets hw hp).ae_eq (Lp.coeFn_add u.val.1 v.val.1)] with t h₀ h₁ h₂ h₃
    exact h₀.symm.trans (h₃.trans (congrArg₂ (·+·) h₁ h₂))
  have hsmul (c : ℝ) (u : X) : F (c • u) = fun t => c • F u t := by
    apply ((hCont (c • u)).ae_eq_iff_eq volume (continuous_const.smul (hCont u))).mp
    filter_upwards [(hF (c • u)).1,(hF u).1,
      (hilbertPriceBand_nullSets hw hp).ae_eq (Lp.coeFn_smul c u.val.1)] with t h₀ h₁ h₂
    exact h₀.symm.trans (h₂.trans (congrArg (c • ·) h₁))
  let A : X →ₗ[ℝ] C(Icc a (a+1),H) :=
    { toFun := fun u => ⟨fun z => F u z,(hCont u).comp continuous_subtype_val⟩
      map_add' u v := by ext z; exact congrFun (hadd u v) z.val
      map_smul' c u := by ext z; exact congrFun (hsmul c u) z.val }
  let K := (Real.sqrt b)⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (Real.sqrt_nonneg b)
  have hBnd (u : X) : ‖A u‖ ≤ (2*K)*‖u‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    have hg₀ := weightedHilbertPrice_restrict_bound hw a b hb hB u.val.1
    have hg₁ := weightedHilbertPrice_restrict_bound hw a b hb hB u.val.2
    change ‖F u z‖ ≤ _
    calc
      _ ≤ Real.sqrt (∫ t in a..(a+1), ‖u.val.1 t‖^2)+Real.sqrt (∫ t in a..(a+1), ‖u.val.2 t‖^2) :=
        (hF u).2.2.2 a hg₀.1 hg₁.1 z z.property
      _ ≤ K*‖u.val.1‖+K*‖u.val.2‖ := add_le_add hg₀.2 hg₁.2
      _ ≤ K*‖u‖+K*‖u‖ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hK)
      _ = _ := by ring
  refine ⟨A.mkContinuous (2*K) hBnd,LinearMap.mkContinuous_norm_le _ (by positivity) _,fun u => ?_⟩
  exact ((hF u).1).mono (fun x hx _ => hx.symm)

end DufetelleMath.Analysis
