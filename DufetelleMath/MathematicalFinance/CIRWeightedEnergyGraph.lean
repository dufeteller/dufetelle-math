/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceLocalization
import Foundations.Probability.GammaPowerMoments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Foundations.MeasureTheory.LocalWeightedL2
import Foundations.Probability.GammaHardy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The closed CIR spatial energy graph and its physical weak derivatives. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The stationary price-band weight tensored with either of the two
gamma factor weights. -/
noncomputable def cirEnergyMeasure (ν rate j : ℝ) (heavy : Bool) : Measure (ℝ × ℝ) :=
  (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)).prod
    ((gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1)))

theorem cirEnergyMeasure_locallyFinite {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy) := by
  let μ := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let w (y : ℝ) := if heavy then 1+y else 1
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  have hW : Continuous (cirPriceBandWeight j) := by
    unfold cirPriceBandWeight
    fun_prop
  have hw : Continuous w := by cases heavy <;> simp [w] <;> fun_prop
  let : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hW
  let : IsLocallyFiniteMeasure (γ.withDensity (fun y => ENNReal.ofReal (w y))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hw
  change IsLocallyFiniteMeasure (μ.prod _)
  infer_instance

/-- Smooth spatial profiles with a compact support in the positive-factor
interior. -/
def cirInteriorTests : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ {z | 0 < z.2}}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
    exact (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)
  smul_mem' := by
    intro c f hf
    refine ⟨hf.1.const_smul c, hf.2.1.smul_left (f := fun _ : ℝ × ℝ => c), ?_⟩
    change tsupport (fun z : ℝ × ℝ => c • f z) ⊆ _
    exact (tsupport_smul_subset_right (fun _ => c) f).trans hf.2.2

private theorem cirInteriorTest_smooth (u : cirInteriorTests) : ContDiff ℝ ∞ u.val := by
  have h : ContDiff ℝ ∞ u.val ∧ HasCompactSupport u.val ∧ tsupport u.val ⊆ {z : ℝ × ℝ | 0 < z.2} := u.prop
  exact h.1

private theorem cirInteriorTest_compact (u : cirInteriorTests) : HasCompactSupport u.val := by
  have h : ContDiff ℝ ∞ u.val ∧ HasCompactSupport u.val ∧ tsupport u.val ⊆ {z : ℝ × ℝ | 0 < z.2} := u.prop
  exact h.2.1

/-- The three components of the physical energy are the value and the
price and factor derivatives multiplied by the square roots of their weights. -/
noncomputable def cirEnergyJet (ν rate : ℝ) (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![f z,
    Real.sqrt (rate*z.2/ν) * fderiv ℝ f z (1, 0),
    Real.sqrt z.2 * fderiv ℝ f z (0, 1)]

/-- Smooth compact interior jets are square integrable in the weighted pivot. -/
theorem memLp_cirEnergyJet (ν rate : ℝ) (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ]
    (u : cirInteriorTests) : MemLp (cirEnergyJet ν rate u.val) 2 μ := by
  have hu := (cirInteriorTest_smooth u)
  have hs := cirInteriorTest_compact u
  have hD : Continuous (fderiv ℝ u.val) := hu.continuous_fderiv (by simp)
  have hcont : Continuous (cirEnergyJet ν rate u.val) := by
    unfold cirEnergyJet
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    have hX := (Real.continuous_sqrt.comp (show Continuous (fun z : ℝ × ℝ => rate*z.2/ν) by fun_prop)).mul
      (hD.clm_apply (continuous_const (y := ((1, 0) : ℝ × ℝ))))
    have hY := (Real.continuous_sqrt.comp continuous_snd).mul
      (hD.clm_apply (continuous_const (y := ((0, 1) : ℝ × ℝ))))
    fin_cases i
    · exact hu.continuous
    · exact hX
    · exact hY
  have hSupp : HasCompactSupport (cirEnergyJet ν rate u.val) := by
    refine (hs.union (hs.fderiv (𝕜 := ℝ))).of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ ?_)
    · intro z hz
      by_contra hn
      rw [mem_union, not_or] at hn
      have h₀ := image_eq_zero_of_notMem_tsupport hn.1
      have h₁ : fderiv ℝ u.val z = 0 := image_eq_zero_of_notMem_tsupport hn.2
      exact hz (by simp [cirEnergyJet, h₀, h₁])
    · exact (isClosed_tsupport _).union (isClosed_tsupport _)
  exact hcont.memLp_of_hasCompactSupport hSupp

/-- The physical jet as a linear map into the Hilbert space of weighted
square-integrable vector fields. -/
noncomputable def cirInteriorTestJetLinearMap
    (ν rate : ℝ) (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] :
    cirInteriorTests →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 μ where
  toFun u := (memLp_cirEnergyJet ν rate μ u).toLp (cirEnergyJet ν rate u.val)
  map_add' u v := by
    have heq : cirEnergyJet ν rate (u+v).val = cirEnergyJet ν rate u.val + cirEnergyJet ν rate v.val := by
      funext z
      change cirEnergyJet ν rate (u.val+v.val) z = _
      have hd := fderiv_add ((cirInteriorTest_smooth u).differentiable (by simp) z)
        ((cirInteriorTest_smooth v).differentiable (by simp) z)
      ext i
      fin_cases i <;> simp [cirEnergyJet, hd, mul_add]
    exact (MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun heq))).trans
      (MemLp.toLp_add _ _)
  map_smul' c u := by
    have heq : cirEnergyJet ν rate (c • u).val = c • cirEnergyJet ν rate u.val := by
      funext z
      change cirEnergyJet ν rate (c • u.val) z = _
      have hd := fderiv_const_smul ((cirInteriorTest_smooth u).differentiable (by simp) z) c
      ext i
      fin_cases i <;> simp [cirEnergyJet, hd, smul_eq_mul, mul_left_comm]
    exact (MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun heq))).trans
      (MemLp.toLp_const_smul _ _)

/-- The closed spatial graph is the closure of the physical weighted jets
of compactly supported interior tests. -/
noncomputable def cirClosedEnergyGraph (ν rate : ℝ)
    (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) :=
  (cirInteriorTestJetLinearMap ν rate μ).range.topologicalClosure

/-- The closure of the smooth weighted jets is complete in the inherited
Hilbert norm. -/
instance cirClosedEnergyGraph_completeSpace (ν rate : ℝ)
    (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] :
    CompleteSpace (cirClosedEnergyGraph ν rate μ) :=
  (cirInteriorTestJetLinearMap ν rate μ).range.isClosed_topologicalClosure.completeSpace_coe

/-- On the smooth test core the graph norm is precisely the sum of the
three physical squared energies. -/
theorem cirInteriorTestJet_norm_sq {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, 0 ≤ z.2)
    (u : cirInteriorTests) :
    ‖cirInteriorTestJetLinearMap ν rate μ u‖^2 =
      ∫ z, (u.val z)^2 + (rate*z.2/ν)*(fderiv ℝ u.val z (1,0))^2 +
        z.2*(fderiv ℝ u.val z (0,1))^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_cirEnergyJet ν rate μ u).coeFn_toLp, hμ] with z hz hy
  change (cirInteriorTestJetLinearMap ν rate μ u) z = cirEnergyJet ν rate u.val z at hz
  rw [hz, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  have hm : 0 ≤ rate*z.2/ν := div_nonneg (mul_nonneg hr.le hy) hν.le
  simp [cirEnergyJet, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hy, Real.sq_sqrt hm]

/-- Each of the three energy components extends to a bounded projection
on the closed graph. -/
noncomputable def cirClosedEnergyGraph_component
    (ν rate : ℝ) (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] (i : Fin 3) :
    cirClosedEnergyGraph ν rate μ →L[ℝ] Lp ℝ 2 μ :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).compLpL 2 μ).comp
    (cirClosedEnergyGraph ν rate μ).subtypeL

/-- Closure preserves the interpretation of each coordinate against the
corresponding smooth weighted jet. -/
theorem cirClosedEnergyGraph_component_on_test (ν rate : ℝ)
    (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ] (i : Fin 3) (u : cirInteriorTests) :
    cirClosedEnergyGraph_component ν rate μ i
        ⟨cirInteriorTestJetLinearMap ν rate μ u, Submodule.le_topologicalClosure _ ⟨u, rfl⟩⟩
      =ᵐ[μ] fun z => (cirEnergyJet ν rate u.val z) i := by
  let A := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  change A.compLpL 2 μ (cirInteriorTestJetLinearMap ν rate μ u) =ᵐ[μ]
    fun z => (cirEnergyJet ν rate u.val z) i
  filter_upwards [A.coeFn_compLpL (p := 2) (μ := μ) (cirInteriorTestJetLinearMap ν rate μ u),
    (memLp_cirEnergyJet ν rate μ u).coeFn_toLp] with z hz hz'
  change (cirInteriorTestJetLinearMap ν rate μ u) z = cirEnergyJet ν rate u.val z at hz'
  rw [hz, hz']
  rfl

/-- Density of the stationary weighted price and factor measure. -/
noncomputable def cirEnergyDensity (ν rate j : ℝ) (heavy : Bool) (z : ℝ × ℝ) : ℝ :=
  cirPriceBandWeight j z.1 * (gammaPDFReal ν rate z.2*(if heavy then 1+z.2 else 1))

/-- The two-weight graph pivot has the product density with respect to
Lebesgue measure in price and factor. -/
theorem cirEnergyMeasure_eq_withDensity (ν rate j : ℝ) (heavy : Bool) :
    cirEnergyMeasure ν rate j heavy =
      volume.withDensity (fun z => ENNReal.ofReal (cirEnergyDensity ν rate j heavy z)) := by
  let w := cirPriceBandWeight j
  let σ (y : ℝ) := if heavy then 1+y else 1
  have hw : Continuous w := by unfold w cirPriceBandWeight; fun_prop
  have hσ : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  have hp : Measurable (gammaPDF ν rate) := (measurable_gammaPDFReal ν rate).ennreal_ofReal
  have hd : Measurable (fun y => gammaPDF ν rate y * ENNReal.ofReal (σ y)) := hp.mul hσ.measurable.ennreal_ofReal
  rw [cirEnergyMeasure, gammaMeasure, ← withDensity_mul _ hp hσ.measurable.ennreal_ofReal]
  change (volume.withDensity (fun x => ENNReal.ofReal (w x))).prod
      (volume.withDensity (fun y => gammaPDF ν rate y * ENNReal.ofReal (σ y))) = _
  rw [prod_withDensity hw.measurable.ennreal_ofReal hd, Measure.volume_eq_prod]
  refine withDensity_congr_ae (Eventually.of_forall fun z => ?_)
  change ENNReal.ofReal (w z.1)*(ENNReal.ofReal (gammaPDFReal ν rate z.2)*ENNReal.ofReal (σ z.2)) = _
  by_cases hy : 0 ≤ z.2
  · have hs : 0 ≤ σ z.2 := by by_cases hh : heavy <;> simp [σ, hh]; positivity
    rw [← ENNReal.ofReal_mul' hs, ← ENNReal.ofReal_mul (show 0 ≤ w z.1 from Real.exp_nonneg _)]
    rfl
  · have hzero : gammaPDFReal ν rate z.2 = 0 := by rw [gammaPDFReal, ite_eq_right hy]
    simp [cirEnergyDensity, hzero]

/-- On the positive-factor interior the density is continuous and
strictly positive. -/
theorem cirEnergyDensity_interior {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) :
    ContinuousOn (cirEnergyDensity ν rate j heavy) {z : ℝ × ℝ | 0 < z.2} ∧
      ∀ z : ℝ × ℝ, 0 < z.2 → 0 < cirEnergyDensity ν rate j heavy z := by
  let w := cirPriceBandWeight j
  let σ (y : ℝ) := if heavy then 1+y else 1
  have hw : Continuous w := by unfold w cirPriceBandWeight; fun_prop
  have hσ : Continuous σ := by cases heavy <;> simp [σ] <;> fun_prop
  have hpdf : ContinuousOn (gammaPDFReal ν rate) (Ioi 0) := fun y hy =>
    (DufetelleMath.Probability.hasDerivAt_gammaPDFReal_interior ν rate y hy).continuousAt.continuousWithinAt
  refine ⟨(hw.comp continuous_fst).continuousOn.mul
    (((hpdf.comp continuous_snd.continuousOn (fun _ hz => hz)).mul (hσ.comp continuous_snd).continuousOn)), ?_⟩
  intro z hz
  have hs : 0 < σ z.2 := by by_cases hh : heavy <;> simp [σ, hh]; positivity
  exact mul_pos (Real.exp_pos _) (mul_pos (gammaPDFReal_pos hν hr hz) hs)

/-- The price and factor density is measurable. -/
theorem cirEnergyDensity_measurable (ν rate j : ℝ) (heavy : Bool) :
    Measurable (cirEnergyDensity ν rate j heavy) := by
  have hW : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  have hσ : Measurable (fun y : ℝ => if heavy then 1+y else 1) := by
    cases heavy
    · exact measurable_const
    · exact measurable_const.add measurable_id
  exact (hW.measurable.comp measurable_fst).mul
    (((measurable_gammaPDFReal ν rate).mul hσ).comp measurable_snd)

/-- The density is nonnegative on the full product. -/
theorem cirEnergyDensity_nonneg {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    (z : ℝ × ℝ) : 0 ≤ cirEnergyDensity ν rate j heavy z := by
  by_cases hz : 0 < z.2
  · exact ((cirEnergyDensity_interior hν hr j heavy).2 z hz).le
  · rcases (le_of_not_gt hz).eq_or_lt with hzero | hneg
    · unfold cirEnergyDensity
      rw [hzero]
      have hw₀ : 0 ≤ cirPriceBandWeight j z.1 := Real.exp_nonneg _
      cases heavy <;> simpa using mul_nonneg hw₀ (gammaPDFReal_nonneg hν hr 0)
    · unfold cirEnergyDensity
      rw [gammaPDFReal, ite_eq_right (not_le.mpr hneg), zero_mul, mul_zero]

/-- The CIR graph measure is concentrated on the positive-factor interior
when the reference shape exceeds one. -/
theorem cirEnergyMeasure_ae_factor_pos {ν rate : ℝ} (hν : 1 < ν) (j : ℝ) (heavy : Bool) :
    ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, 0 < z.2 := by
  rw [cirEnergyMeasure_eq_withDensity, ae_withDensity_iff (cirEnergyDensity_measurable ν rate j heavy).ennreal_ofReal]
  refine Eventually.of_forall fun z hz => ?_
  by_contra h
  apply hz
  have h0 : gammaPDFReal ν rate z.2 = 0 := by
    rcases (le_of_not_gt h).eq_or_lt with hzero | hneg
    · rw [hzero, gammaPDFReal, ite_eq_left le_rfl,
        Real.zero_rpow (show ν-1 ≠ 0 by linarith)]
      ring
    · rw [gammaPDFReal, ite_eq_right (not_le.mpr hneg)]
  simp [cirEnergyDensity, h0]

private theorem compactTest_div_weight {X : Type*} [TopologicalSpace X]
    {f d : X → ℝ} {U : Set X} (hU : IsOpen U) (hf : Continuous f)
    (hComp : HasCompactSupport f) (hSupp : tsupport f ⊆ U)
    (hd : ContinuousOn d U) (hp : ∀ x ∈ U, 0 < d x) :
    Continuous (fun x => f x/d x) ∧ HasCompactSupport (fun x => f x/d x) := by
  have hs : tsupport (fun x => f x/d x) ⊆ tsupport f := by
    simp_rw [div_eq_mul_inv]
    exact tsupport_mul_subset_left
  refine ⟨?_, hComp.of_isClosed_subset (isClosed_tsupport _) hs⟩
  apply continuous_of_tsupport
  intro x hx
  have hmem : x ∈ U := hSupp (hs hx)
  exact hf.continuousAt.div ((hd x hmem).continuousAt (hU.mem_nhds hmem)) (hp x hmem).ne'

private theorem integral_test_div_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (d a f : X → ℝ) (hd : Measurable d) (hd₀ : ∀ x, 0 ≤ d x)
    (hdf : ∀ x, f x ≠ 0 → d x ≠ 0) :
    (∫ z, a z*(f z/d z) ∂μ.withDensity (fun x => ENNReal.ofReal (d x))) = ∫ z, a z*f z ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (ENNReal.ofReal (d z)).toReal • (a z*(f z/d z)) = a z*f z
  rw [ENNReal.toReal_ofReal (hd₀ z), smul_eq_mul]
  by_cases h : f z = 0
  · simp [h]
  · calc
      _ = a z * ((f z/d z)*d z) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (hdf z h)]

private theorem integral_mul_directional_derivative {f g : (ℝ × ℝ) → ℝ} (v : ℝ × ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hF : HasCompactSupport f) (hG : HasCompactSupport g) :
    (∫ z, f z*fderiv ℝ g z v) = -(∫ z, fderiv ℝ f z v*g z) := by
  have hdf : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg : Continuous (fun z => fderiv ℝ g z v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdf.mul hg.continuous).integrable_of_hasCompactSupport hG.mul_left)
    ((hf.continuous.mul hdg).integrable_of_hasCompactSupport hF.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hF.mul_right)
    (fun z _ => hf.differentiable (by simp) z) (fun z _ => hg.differentiable (by simp) z)

/-- A continuous equation of spatial jets that holds on the smooth core
passes to the closed graph. -/
theorem cirClosedEnergyGraph_test_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ν rate : ℝ)
    (μ : Measure (ℝ × ℝ)) [IsLocallyFiniteMeasure μ]
    (A B : Lp (EuclideanSpace ℝ (Fin 3)) 2 μ →L[ℝ] E)
    (hCore : ∀ u, A (cirInteriorTestJetLinearMap ν rate μ u) = B (cirInteriorTestJetLinearMap ν rate μ u))
    (x : cirClosedEnergyGraph ν rate μ) : A x.val = B x.val := by
  have hx := x.prop
  change x.val ∈ closure ((cirInteriorTestJetLinearMap ν rate μ).range : Set _) at hx
  exact closure_minimal (by rintro _ ⟨u, rfl⟩; exact hCore u)
    (isClosed_eq A.continuous B.continuous) hx

/-- Integration by parts on the closed physical graph, with compact
interior tests divided by the local weight. -/
theorem cirClosedEnergyGraph_weak_component_pairing
    {ν rate : ℝ} (j : ℝ) (heavy : Bool)
    (hν : 0 < ν) (hr : 0 < rate)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (i : Fin 3) (v : ℝ × ℝ) (r : (ℝ × ℝ) → ℝ) (hrC : ContinuousOn r {z | 0 < z.2})
    (hrP : ∀ z : ℝ × ℝ, 0 < z.2 → 0 < r z)
    (hJet : ∀ (u : (ℝ × ℝ) → ℝ) z, (cirEnergyJet ν rate u z) i = r z * fderiv ℝ u z v)
    (ψ : cirInteriorTests) (x : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let d := cirEnergyDensity ν rate j heavy
    (∫ z, cirClosedEnergyGraph_component ν rate μ i x z * (ψ.val z / (d z*r z)) ∂μ) =
      -(∫ z, cirClosedEnergyGraph_component ν rate μ 0 x z * (fderiv ℝ ψ.val z v / d z) ∂μ) := by
  intro μ d
  have hμEq : μ = volume.withDensity (fun z => ENNReal.ofReal (d z)) :=
    cirEnergyMeasure_eq_withDensity ν rate j heavy
  let U := {z : ℝ × ℝ | 0 < z.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  obtain ⟨hdC, hdP⟩ := cirEnergyDensity_interior hν hr j heavy
  have hdM : Measurable d := cirEnergyDensity_measurable ν rate j heavy
  have hd₀ (z : ℝ × ℝ) : 0 ≤ d z := cirEnergyDensity_nonneg hν hr j heavy z
  obtain ⟨hψ, hψComp, hψSupp⟩ := show ContDiff ℝ ∞ ψ.val ∧ HasCompactSupport ψ.val ∧
     tsupport ψ.val ⊆ U from ψ.prop
  let χ z := fderiv ℝ ψ.val z v
  have hχ : Continuous χ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχComp : HasCompactSupport χ := hψComp.fderiv_apply (𝕜 := ℝ) v
  have hχSupp : tsupport χ ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hψSupp
  let ti z := ψ.val z/(d z*r z)
  let t₀ z := χ z/d z
  have hti : MemLp ti 2 μ := by
    have h := compactTest_div_weight hU hψ.continuous hψComp hψSupp (hdC.mul hrC)
      (fun z hz => mul_pos (hdP z hz) (hrP z hz))
    exact h.1.memLp_of_hasCompactSupport h.2
  have ht₀ : MemLp t₀ 2 μ := by
    have h := compactTest_div_weight hU hχ hχComp hχSupp hdC (fun z => hdP z)
    exact h.1.memLp_of_hasCompactSupport h.2
  let Pi (k : Fin 3) := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k).compLpL 2 μ
  let A := (innerSL ℝ (hti.toLp ti)).comp (Pi i)
  let B := -((innerSL ℝ (ht₀.toLp t₀)).comp (Pi 0))
  have hPair (k : Fin 3) (u : cirInteriorTests) (q : (ℝ × ℝ) → ℝ) (hq : MemLp q 2 μ) :
      (innerSL ℝ (hq.toLp q)).comp (Pi k) (cirInteriorTestJetLinearMap ν rate μ u) =
        ∫ z, q z * (cirEnergyJet ν rate u.val z) k ∂μ := by
    change ⟪hq.toLp q, Pi k (cirInteriorTestJetLinearMap ν rate μ u)⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    have hz := cirClosedEnergyGraph_component_on_test ν rate μ k u
    filter_upwards [hq.coeFn_toLp, hz] with z hqz hzz
    change Pi k (cirInteriorTestJetLinearMap ν rate μ u) z = _ at hzz
    rw [hqz, hzz]
    exact real_inner_comm _ _
  have hd' (f : (ℝ × ℝ) → ℝ) (hf : tsupport f ⊆ U) (z : ℝ × ℝ) (hz : f z ≠ 0) : d z ≠ 0 :=
    (hdP z (hf (subset_tsupport _ hz))).ne'
  have hC : ∀ u : cirInteriorTests, A (cirInteriorTestJetLinearMap ν rate μ u) =
      B (cirInteriorTestJetLinearMap ν rate μ u) := by
    intro u
    have hu : ContDiff ℝ ∞ u.val ∧ HasCompactSupport u.val ∧ tsupport u.val ⊆ U := u.prop
    change (innerSL ℝ (hti.toLp ti)).comp (Pi i) _ = -((innerSL ℝ (ht₀.toLp t₀)).comp (Pi 0) _)
    rw [hPair i u ti hti, hPair 0 u t₀ ht₀]
    have hL : (∫ z, ti z * (cirEnergyJet ν rate u.val z) i ∂μ) = ∫ z, fderiv ℝ u.val z v*ψ.val z := by
      calc
        _ = ∫ z, fderiv ℝ u.val z v*(ψ.val z/d z) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun z => by
            change ti z * (cirEnergyJet ν rate u.val z) i = fderiv ℝ u.val z v*(ψ.val z/d z)
            rw [hJet]
            by_cases hp : ψ.val z = 0
            · simp [ti, hp]
            · have hz := hψSupp (subset_tsupport _ hp)
              dsimp only [ti]
              field_simp [(hrP z hz).ne', hd' ψ.val hψSupp z hp]
        _ = _ := by
          rw [hμEq]
          exact integral_test_div_density volume d (fun z => fderiv ℝ u.val z v) ψ.val hdM hd₀ (hd' ψ.val hψSupp)
    have hR : (∫ z, t₀ z * (cirEnergyJet ν rate u.val z) 0 ∂μ) = ∫ z, u.val z*χ z := by
      calc
        _ = ∫ z, u.val z*(χ z/d z) ∂μ := by
          exact integral_congr_ae (Eventually.of_forall fun z => by
            change (χ z/d z)*u.val z = u.val z*(χ z/d z)
            exact mul_comm _ _)
        _ = _ := by
          rw [hμEq]
          exact integral_test_div_density volume d u.val χ hdM hd₀ (hd' χ hχSupp)
    rw [hL, hR]
    simpa only [mul_comm] using integral_mul_directional_derivative v hψ hu.1 hψComp hu.2.1
  have hEq := cirClosedEnergyGraph_test_identity ν rate μ A B hC x
  change ⟪hti.toLp ti, cirClosedEnergyGraph_component ν rate μ i x⟫_ℝ =
    -⟪ht₀.toLp t₀, cirClosedEnergyGraph_component ν rate μ 0 x⟫_ℝ at hEq
  rw [L2.inner_def, L2.inner_def] at hEq
  have hs (k : Fin 3) (q : (ℝ × ℝ) → ℝ) (hq : MemLp q 2 μ) :
      (∫ z, ⟪hq.toLp q z, cirClosedEnergyGraph_component ν rate μ k x z⟫_ℝ ∂μ) =
        ∫ z, cirClosedEnergyGraph_component ν rate μ k x z*q z ∂μ := by
    exact integral_congr_ae ((hq.coeFn_toLp).mono fun z hz => by
      change ⟪hq.toLp q z, cirClosedEnergyGraph_component ν rate μ k x z⟫_ℝ =
        cirClosedEnergyGraph_component ν rate μ k x z*q z
      rw [hz]
      rfl)
  rw [hs i ti hti, hs 0 t₀ ht₀] at hEq
  exact hEq

/-- The price and factor coordinates of the closed CIR jet satisfy the
two distributional integration-by-parts equations on the interior. -/
theorem cirClosedEnergyGraph_price_factor_weak_pairings
    {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (ψ : cirInteriorTests) (x : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let a := cirClosedEnergyGraph_component ν rate μ 0 x
    let b := cirClosedEnergyGraph_component ν rate μ 1 x
    let c := cirClosedEnergyGraph_component ν rate μ 2 x
    let d := cirEnergyDensity ν rate j heavy
    (∫ z, b z * (ψ.val z / (d z * Real.sqrt (rate*z.2/ν))) ∂μ) =
      -(∫ z, a z * (fderiv ℝ ψ.val z (1,0) / d z) ∂μ) ∧
    (∫ z, c z * (ψ.val z / (d z * Real.sqrt z.2)) ∂μ) =
      -(∫ z, a z * (fderiv ℝ ψ.val z (0,1) / d z) ∂μ) := by
  intro μ a b c d
  have hX : Continuous (fun z : ℝ × ℝ => Real.sqrt (rate*z.2/ν)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hY : Continuous (fun z : ℝ × ℝ => Real.sqrt z.2) := Real.continuous_sqrt.comp continuous_snd
  constructor
  · exact cirClosedEnergyGraph_weak_component_pairing j heavy hν hr 1 (1,0)
      (fun z => Real.sqrt (rate*z.2/ν)) hX.continuousOn
      (fun _ hz => Real.sqrt_pos.mpr (div_pos (mul_pos hr hz) hν)) (fun _ _ => rfl) ψ x
  · exact cirClosedEnergyGraph_weak_component_pairing j heavy hν hr 2 (0,1)
      (fun z => Real.sqrt z.2) hY.continuousOn
      (fun _ hz => Real.sqrt_pos.mpr hz) (fun _ _ => rfl) ψ x

private theorem cirClosedEnergyGraph_weak_component_zero
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (i : Fin 3) (v : ℝ × ℝ) (r : (ℝ × ℝ) → ℝ) (hrM : Measurable r)
    (hrC : ContinuousOn r {z | 0 < z.2}) (hrP : ∀ z : ℝ × ℝ, 0 < z.2 → 0 < r z)
    (hJet : ∀ (u : (ℝ × ℝ) → ℝ) z, (cirEnergyJet ν rate u z) i = r z*fderiv ℝ u z v)
    (x : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    (hZero : cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 x = 0) :
    cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) i x = 0 := by
  let U := {z : ℝ × ℝ | 0 < z.2}
  let μ := cirEnergyMeasure ν rate j heavy
  let d := cirEnergyDensity ν rate j heavy
  let a := cirClosedEnergyGraph_component ν rate μ 0 x
  let b := cirClosedEnergyGraph_component ν rate μ i x
  have hν₀ : 0 < ν := by linarith
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hMeas : Measurable d := cirEnergyDensity_measurable ν rate j heavy
  have hμEq : μ = volume.withDensity (fun z => ENNReal.ofReal (d z)) :=
    cirEnergyMeasure_eq_withDensity ν rate j heavy
  have hb : MemLp b 2 μ := Lp.memLp b
  have hb' : MemLp b 2 (volume.withDensity (fun z => ENNReal.ofReal (d z))) := hμEq ▸ hb
  obtain ⟨hDC, hDP⟩ := cirEnergyDensity_interior hν₀ hr j heavy
  have hd₀ : ∀ z, 0 ≤ d z := cirEnergyDensity_nonneg hν₀ hr j heavy
  have hLoc : LocallyIntegrableOn (fun z => b z/r z) U volume :=
    DufetelleMath.MeasureTheory.locallyIntegrableOn_div_of_weighted_memLp_two
      volume hU d r b hMeas hrM hd₀ hDC hrC (fun z hz => ⟨hDP z hz, hrP z hz⟩) hb'
  have ha : ∀ᵐ z ∂μ, a z = 0 := by
    change ∀ᵐ z ∂μ, cirClosedEnergyGraph_component ν rate μ 0 x z = 0
    rw [hZero]
    exact Lp.coeFn_zero ℝ 2 μ
  have hDist : ∀ᵐ z, z ∈ U → b z/r z = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro ψ hψ hComp hSupp
    let φ : cirInteriorTests := ⟨ψ, hψ, hComp, hSupp⟩
    have h := cirClosedEnergyGraph_weak_component_pairing j heavy hν₀ hr i v r hrC hrP hJet φ x
    change (∫ z, b z * (ψ z/(d z*r z)) ∂μ) = -(∫ z, a z * (fderiv ℝ ψ z v/d z) ∂μ) at h
    have hR : (∫ z, a z * (fderiv ℝ ψ z v/d z) ∂μ) = 0 := by
      calc
        _ = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂μ := integral_congr_ae
          (ha.mono fun z hz => by change a z * _ = 0; rw [hz, zero_mul])
        _ = _ := integral_zero _ _
    rw [hR, neg_zero] at h
    have hA : (∫ z, ψ z • (b z/r z)) = ∫ z, b z*(ψ z/(d z*r z)) ∂μ := by
      calc
        _ = ∫ z, (b z/r z)*ψ z :=
          integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
        _ = ∫ z, (b z/r z)*(ψ z/d z) ∂volume.withDensity (fun z => ENNReal.ofReal (d z)) :=
          (integral_test_div_density volume d (fun z => b z/r z) ψ hMeas hd₀ (fun z hz =>
            (hDP z (hSupp (subset_tsupport _ hz))).ne')).symm
        _ = ∫ z, (b z/r z)*(ψ z/d z) ∂μ :=
          congrArg (fun m => ∫ z, (b z/r z)*(ψ z/d z) ∂m) hμEq.symm
        _ = _ := integral_congr_ae (Eventually.of_forall fun z => by
          change (b z/r z)*(ψ z/d z) = b z*(ψ z/(d z*r z))
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring)
    exact hA.trans h
  have hAc : μ ≪ volume := hμEq.symm ▸ withDensity_absolutelyContinuous volume _
  have hAE : ∀ᵐ z ∂μ, z ∈ U → b z/r z = 0 := hDist.filter_mono hAc.ae_le
  have hPos : ∀ᵐ z ∂μ, z ∈ U := cirEnergyMeasure_ae_factor_pos hν j heavy
  have hbZero : ∀ᵐ z ∂μ, b z = 0 := by
    filter_upwards [hAE, hPos] with z hz hz'
    exact (div_eq_zero_iff.mp (hz hz')).resolve_right (hrP z hz').ne'
  have hEq : b =ᵐ[μ] (0 : (ℝ × ℝ) → ℝ) := hbZero
  exact Lp.ext (hEq.trans (Lp.coeFn_zero ℝ 2 μ).symm)

/-- On the closed physical CIR jet graph the density component uniquely
determines both weak derivatives. -/
theorem cirClosedEnergyGraph_state_injective
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    Function.Injective (cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0) := by
  let μ := cirEnergyMeasure ν rate j heavy
  let coord := cirClosedEnergyGraph_component ν rate μ
  intro x y hxy
  let z := x-y
  have hz : coord 0 z = 0 := by
    change coord 0 (x-y) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  have hX : Continuous (fun z : ℝ × ℝ => Real.sqrt (rate*z.2/ν)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hY : Continuous (fun z : ℝ × ℝ => Real.sqrt z.2) := Real.continuous_sqrt.comp continuous_snd
  have hν₀ : 0 < ν := by linarith
  have hzX : coord 1 z = 0 :=
    cirClosedEnergyGraph_weak_component_zero hν hr j heavy 1 (1,0) _ hX.measurable hX.continuousOn
      (fun _ hx => Real.sqrt_pos.mpr (div_pos (mul_pos hr hx) hν₀)) (fun _ _ => rfl) z hz
  have hzY : coord 2 z = 0 :=
    cirClosedEnergyGraph_weak_component_zero hν hr j heavy 2 (0,1) _ hY.measurable hY.continuousOn
      (fun _ hx => Real.sqrt_pos.mpr hx) (fun _ _ => rfl) z hz
  have hAll (i : Fin 3) : coord i z = 0 := by fin_cases i; exact hz; exact hzX; exact hzY
  have hPair (i : Fin 3) : ∀ᵐ q ∂μ, (z.val q) i = 0 := by
    let A := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
    filter_upwards [A.coeFn_compLpL (p := 2) (μ := μ) z.val, Lp.coeFn_zero ℝ 2 μ] with q hq hq₀
    change coord i z q = (z.val q) i at hq
    rw [← hq, hAll]; exact hq₀
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hPair, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 μ] with q hq hq₀
  change z.val q = (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) q
  rw [hq₀]
  ext i
  exact hq i

end DufetelleMath.MathematicalFinance
