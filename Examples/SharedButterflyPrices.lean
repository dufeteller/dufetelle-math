import DufetelleMath.MathematicalFinance.ButterflyPricing
import Mathlib.Data.Fin.VecNotation

/-! True prices in the shared-vertex example of V13, §54.2. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DufetelleMath.Examples.SharedButterflyPrices

open MathematicalFinance Optimization

private noncomputable def quotedMarket : OneFixingMarket (Fin 5) where
  forward := 2
  strikes k := k.val
  quotes k := let price : ℝ := (![0, 0, 1 / 3, 1, 2] : Fin 5 → ℝ) k; ⟨some price, some price⟩

private noncomputable def digitalPair (x : ℝ) : ℝ :=
  (if 3 / 2 ≤ x then 1 else 0) + (if 5 / 2 ≤ x then 1 else 0)

private noncomputable def spline (x : ℝ) : ℝ := 2 + putPayoff 1 x - putPayoff 3 x
private noncomputable def centralHat (x : ℝ) : ℝ := putPayoff 3 x - 2 * putPayoff 2 x + putPayoff 1 x

private theorem payoff_bounds (x : ℝ) :
    spline x - centralHat x ≤ digitalPair x ∧ digitalPair x ≤ spline x + centralHat x := by
  simp only [spline, centralHat, digitalPair, putPayoff, max_def]
  split_ifs <;> constructor <;> linarith

private theorem integral_of_grid_put (μ : quotedMarket.Law) (k : Fin 5) :
    ∫ x, putPayoff (k.val : ℝ) x ∂(μ.val : Measure ℝ) = (![0, 0, 1 / 3, 1, 2] : Fin 5 → ℝ) k :=
  le_antisymm (μ.2.2.2.2 k).2 (μ.2.2.2.2 k).1

private theorem physical_bounds (μ : quotedMarket.Law) :
    (2 / 3 : ℝ) ≤ quotedMarket.price μ digitalPair ∧ quotedMarket.price μ digitalPair ≤ 4 / 3 := by
  have hp (k : ℝ) : Integrable (putPayoff k) (μ.val : Measure ℝ) := integrable_putPayoff μ.2.2.1 k
  have hs : Integrable spline (μ.val : Measure ℝ) := ((integrable_const _).add (hp 1)).sub (hp 3)
  have hh : Integrable centralHat (μ.val : Measure ℝ) := ((hp 3).sub ((hp 2).const_mul 2)).add (hp 1)
  have hd : Integrable digitalPair (μ.val : Measure ℝ) := by
    apply quotedMarket.integrable_of_bounded μ (C := 2)
    · unfold digitalPair
      exact (measurable_const.ite measurableSet_Ici measurable_const).add
        (measurable_const.ite measurableSet_Ici measurable_const)
    · intro x _
      unfold digitalPair
      split_ifs <;> norm_num
  have h1 : (∫ x, putPayoff 1 x ∂(μ.val : Measure ℝ)) = 0 := by
    simpa using integral_of_grid_put μ 1
  have h2 : (∫ x, putPayoff 2 x ∂(μ.val : Measure ℝ)) = 1 / 3 := by
    simpa using integral_of_grid_put μ 2
  have h3 : (∫ x, putPayoff 3 x ∂(μ.val : Measure ℝ)) = 1 := by
    simpa using integral_of_grid_put μ 3
  have hs' : ∫ x, spline x ∂(μ.val : Measure ℝ) = 1 := by
    unfold spline
    have hsub := integral_sub ((integrable_const (2 : ℝ)).add (hp 1)) (hp 3)
    have hadd := integral_add (integrable_const (2 : ℝ)) (hp 1)
    simp only [Pi.add_apply] at hsub
    rw [hsub, hadd, h1, h3]
    norm_num
  have hh' : ∫ x, centralHat x ∂(μ.val : Measure ℝ) = 1 / 3 := by
    unfold centralHat
    have hadd := integral_add ((hp 3).sub ((hp 2).const_mul 2)) (hp 1)
    simp only [Pi.sub_apply] at hadd
    rw [hadd, integral_sub (hp 3) ((hp 2).const_mul 2), integral_const_mul, h1, h2, h3]
    norm_num
  have hlo := integral_mono_ae (hs.sub hh) hd (Eventually.of_forall fun x => (payoff_bounds x).1)
  have hhi := integral_mono_ae hd (hs.add hh) (Eventually.of_forall fun x => (payoff_bounds x).2)
  simp only [Pi.sub_apply] at hlo
  rw [integral_sub hs hh, hs', hh'] at hlo
  simp only [Pi.add_apply] at hhi
  rw [integral_add hs hh, hs', hh'] at hhi
  unfold OneFixingMarket.price
  exact ⟨by linarith [hlo], by linarith [hhi]⟩

private noncomputable def barycentricWithThree (u v : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 / 3) • barycentricMeasure u v (3 / 2) + ENNReal.ofReal (1 / 3) • Measure.dirac 3

private theorem integral_barycentricWithThree (u v : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂barycentricWithThree u v =
      (2 / 3) * (∫ x, f x ∂barycentricMeasure u v (3 / 2)) + (1 / 3) * f 3 := by
  have hi (z : ℝ) : Integrable f (Measure.dirac z) := integrable_dirac (by finiteness)
  have hbase : Integrable f (barycentricMeasure u v (3 / 2)) :=
    ((hi u).smul_measure ENNReal.ofReal_ne_top).add_measure ((hi v).smul_measure ENNReal.ofReal_ne_top)
  rw [barycentricWithThree, integral_add_measure (hbase.smul_measure ENNReal.ofReal_ne_top)
    ((hi 3).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, smul_eq_mul, smul_eq_mul]
  norm_num

private noncomputable def actualLaw (u v : ℝ) (hu : 1 ≤ u) (huz : u ≤ 3 / 2)
    (hzv : 3 / 2 ≤ v) (hv : v ≤ 2) : quotedMarket.Law := by
  let ν := barycentricWithThree u v
  let _ := barycentricMeasure_probability huz hzv
  have hν : IsProbabilityMeasure ν := by
    constructor
    change (barycentricWithThree u v) univ = 1
    simp only [barycentricWithThree, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3),
      show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure ν := hν
  refine ⟨ν.toProbabilityMeasure, ?_, ?_, ?_, ?_⟩
  · change ∀ᵐ x ∂barycentricWithThree u v, 0 ≤ x
    rw [barycentricWithThree, ae_add_measure_iff]
    have hp (z : ℝ) (hz : 0 ≤ z) : ∀ᵐ x ∂Measure.dirac z, 0 ≤ x :=
      (ae_dirac_iff (measurableSet_Ici (a := (0 : ℝ)))).mpr hz
    have hb : ∀ᵐ x ∂barycentricMeasure u v (3 / 2), 0 ≤ x := by
      rw [barycentricMeasure, ae_add_measure_iff]
      exact ⟨Measure.ae_smul_measure (hp u (by linarith)) _, Measure.ae_smul_measure (hp v (by linarith)) _⟩
    exact ⟨Measure.ae_smul_measure hb _, Measure.ae_smul_measure (hp 3 (by norm_num)) _⟩
  · change Integrable id ν
    apply Integrable.add_measure
    · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
      apply Integrable.add_measure <;> exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  · change (∫ x, x ∂barycentricWithThree u v) = 2
    rw [integral_barycentricWithThree u v (fun x : ℝ => x), barycentricMeasure_mean huz hzv]
    norm_num
  · intro k
    let strike : ℝ := k.val
    have hk : strike ≤ 1 ∨ 2 ≤ strike := by fin_cases k <;> norm_num [strike]
    have hput := barycentric_replacement_put hu (huz.trans hzv) hv (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa using huz : u * 1 ≤ 3 / 2) (by simpa using hzv : 3 / 2 ≤ v * 1) hk
    have he : (∫ x, putPayoff strike x ∂barycentricWithThree u v) =
        (![0, 0, 1 / 3, 1, 2] : Fin 5 → ℝ) k := by
      rw [integral_barycentricWithThree, integral_barycentricMeasure huz hzv, hput]
      fin_cases k <;> norm_num [strike, putPayoff, DufetelleMath.MeasureTheory.lowerAtomMass,
        DufetelleMath.MeasureTheory.upperAtomMass]
    exact ⟨he.ge, he.le⟩

private theorem upperLaw_price : ∃ μ : quotedMarket.Law, quotedMarket.price μ digitalPair = 4 / 3 := by
  let z : ℝ := 3 / 2
  refine ⟨actualLaw z z (by norm_num [z]) le_rfl le_rfl (by norm_num [z]), ?_⟩
  change (∫ x, digitalPair x ∂barycentricWithThree z z) = 4 / 3
  rw [integral_barycentricWithThree, integral_barycentricMeasure (le_rfl : z ≤ z) le_rfl]
  norm_num [z, digitalPair, DufetelleMath.MeasureTheory.lowerAtomMass, DufetelleMath.MeasureTheory.upperAtomMass]

private theorem lowerLaw_price (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ μ : quotedMarket.Law, quotedMarket.price μ digitalPair =
      2 / 3 + (2 / 3) * (δ / (2 - (3 / 2 - δ))) := by
  refine ⟨actualLaw (3 / 2 - δ) 2 (by linarith) (sub_le_self _ hδ.le) (by norm_num) le_rfl, ?_⟩
  change (∫ x, digitalPair x ∂barycentricWithThree (3 / 2 - δ) 2) = _
  rw [integral_barycentricWithThree, integral_barycentricMeasure (sub_le_self _ hδ.le) (by norm_num)]
  have hlt : 3 / 2 - δ < (3 / 2 : ℝ) := sub_lt_self _ hδ
  have hne : 3 / 2 - δ ≠ (2 : ℝ) := by linarith
  have hlarge : 3 / 2 - δ < (5 / 2 : ℝ) := by linarith
  norm_num [digitalPair, not_le.mpr hlt, not_le.mpr hlarge, DufetelleMath.MeasureTheory.upperAtomMass, hne]
  ring

/-- The example's true continuous-law diameter is two thirds. The high
price is attained, and physical laws approach the low price. -/
theorem shared_vertex_physical_extrema :
    let prices := range fun μ : quotedMarket.Law => quotedMarket.price μ digitalPair
    sInf prices = 2 / 3 ∧ sSup prices = 4 / 3 := by
  let prices := range fun μ : quotedMarket.Law => quotedMarket.price μ digitalPair
  obtain ⟨μ, hμ⟩ := upperLaw_price
  have htop : IsGreatest prices (4 / 3) := ⟨⟨μ, hμ⟩, by
    rintro _ ⟨ν, rfl⟩
    exact (physical_bounds ν).2⟩
  have hlo : (2 / 3 : ℝ) ∈ lowerBounds prices := by
    rintro _ ⟨ν, rfl⟩
    exact (physical_bounds ν).1
  refine ⟨le_antisymm ?_ (le_csInf ⟨_, htop.1⟩ hlo), htop.csSup_eq⟩
  by_contra! hgap
  let ε := sInf prices - 2 / 3
  have hε : 0 < ε := sub_pos.mpr hgap
  let δ : ℝ := min (1 / 4) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by dsimp [ε]; linarith)
  have hδ' : δ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hsmall : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨ν, hν⟩ := lowerLaw_price δ hδ hδ'
  have hb := csInf_le ⟨_, hlo⟩ (show quotedMarket.price ν digitalPair ∈ prices from mem_range_self ν)
  have hratio : δ / (2 - (3 / 2 - δ)) ≤ 2 * δ := by
    apply (div_le_iff₀ (by linarith : 0 < 2 - (3 / 2 - δ))).mpr
    nlinarith [sq_nonneg δ]
  rw [hν] at hb
  dsimp [ε] at hsmall
  linarith

/-- Adding the two separate formula values would double the actual diameter. -/
theorem separate_widths_double_shared_width :
    let prices := range fun μ : quotedMarket.Law => quotedMarket.price μ digitalPair
    sSup prices - sInf prices = 2 / 3 ∧
      2 * ButterflyBudget.availableMass (1 / 2) (1 / 2) (1 / 3) (1 / 3) = 4 / 3 := by
  obtain ⟨hl, hh⟩ := shared_vertex_physical_extrema
  refine ⟨?_, by norm_num [ButterflyBudget.availableMass]⟩
  rw [hl, hh]
  norm_num

end DufetelleMath.Examples.SharedButterflyPrices
