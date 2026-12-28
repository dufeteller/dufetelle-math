/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.FluxVariation
import LSV.Calibration.Comparison.RadonNikodym

/-!
# Stability for arbitrary pairs of conditional probability measures

The reference measure is the sum of the two laws on each fibre.
No density with respect to Lebesgue measure is assumed. The outer
integral requires measurability of the two variation norms and integrability
of the Lyapunov cost. Both conditional means are computed in the theorem.
-/

open MeasureTheory Set Real Filter
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.Comparison
noncomputable section

/-- Each component defines a finite signed measure. This avoids use of the
zero default for a non-integrable vector density in the variation formula. -/
theorem Fibre.fluxIntegrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a M h β : ℝ} {V R b η ρ f : Ω → ℝ}
    (F : Fibre μ V R f M) (H : Bounds V R b η h β) (ha : 0 ≤ a)
    (hρ : ∀ y, |ρ y| ≤ 1) (hv : Measurable V) (hb : Measurable b)
    (hη : Measurable η) (hr : Measurable ρ) :
    FluxIntegrable μ a V b η ρ f M := by
  have hf := F.integrable.aemeasurable
  have hprice : Integrable (fun y => (a * (V y / M)) * f y) μ := by
    simp only [mul_assoc]
    exact F.norm_mass.1.const_mul _
  have bound (y : Ω) : |b y| + (η y)^2 ≤ R y := by
    rcases le_total (|b y| + (η y)^2) 1 with h₀ | h₀
    · exact h₀.trans (H.one_le y)
    exact (Real.self_le_rpow_of_one_le h₀ H.one_lt.le).trans (H.growth y)
  have he (y : Ω) : η y ^ 2 ≤ R y :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (bound y)
  have hfactor : Integrable (fun y => η y ^ 2 * f y) μ :=
    F.budgetInt.mono_nonneg (by apply AEMeasurable.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (F.nonneg y))
      (ae_of_all _ fun y => mul_le_mul_of_nonneg_right (he y) (F.nonneg y))
  refine ⟨hprice,?_,hfactor,?_⟩
  · apply F.budgetInt.mono (by apply AEMeasurable.aestronglyMeasurable; fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (F.nonneg y)]
    exact (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (bound y)) (F.nonneg y)).trans
        (le_abs_self _)
  · apply (hfactor.add hprice).mono (by apply AEMeasurable.aestronglyMeasurable; fun_prop)
    filter_upwards with y
    have hz := mul_nonneg ha (div_pos (H.pos y) F.pos).le
    have hcross : |ρ y * η y * √(a * (V y / M))| ≤ η y ^ 2 + a * (V y / M) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) (hρ y)) (sqrt_nonneg _)).trans ?_
      nlinarith [sq_abs (η y), Real.sq_sqrt hz,
        sq_nonneg (|η y| - √(a * (V y / M)))]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (F.nonneg y),
      Pi.add_apply, ← add_mul]
    exact (mul_le_mul_of_nonneg_right hcross (F.nonneg y)).trans (le_abs_self _)

/-- Two conditional laws at the same time and price. -/
structure LawPair (d : V5.Data) where
  t : ℝ
  x : ℝ
  left : Measure d.I
  right : Measure d.I
  [prob_left : IsProbabilityMeasure left]
  [prob_right : IsProbabilityMeasure right]

attribute [instance] LawPair.prob_left LawPair.prob_right

variable {d : V5.Data} {P : V5.Potential d} {D : V5.Directions d}

namespace LawPair

variable (p : LawPair d)

def comparison : Observation d :=
  ⟨p.t,p.x,p.left + p.right,lawDensity p.left (p.left + p.right),
    lawDensity p.right (p.left + p.right)⟩

def cost (P : V5.Potential d) :=
  (∫ y, P.R (p.t,y.val) ∂p.left) + (∫ y, P.R (p.t,y.val) ∂p.right)

def gap := tvGap p.left.toSignedMeasure p.right.toSignedMeasure

def priceRate (ν : Measure d.I) (y : d.I) :=
  d.a (p.t,p.x) * (profile d p.t p.x y / (∫ z, profile d p.t p.x z ∂ν))

/-- The scale used internally cancels in the physical price rate. -/
theorem priceRate_eq (ν : Measure d.I) (y : d.I) :
    p.priceRate ν y =
      d.a (p.t,p.x) * (d.V (p.t,p.x,y.val) / ∫ z, d.V (p.t,p.x,z.val) ∂ν) := by
  simp only [priceRate, profile, V5.Data.normalized, integral_div]
  rw [div_div_div_cancel_right₀ (d.scale.positive (p.t,p.x)).ne']

def priceGap :=
  tvGap (p.left.withDensityᵥ (p.priceRate p.left))
      (p.right.withDensityᵥ (p.priceRate p.right))

def covariance (ν : Measure d.I) (y : d.I) :=
  d.rho (p.t,p.x,y.val) * d.eta (p.t,p.x,y.val) * √(p.priceRate ν y)

/-- Sum of the four total variations, on the original factor space. -/
def flux :=
  tvGap (p.left.withDensityᵥ (p.priceRate p.left))
      (p.right.withDensityᵥ (p.priceRate p.right)) +
  tvGap (p.left.withDensityᵥ (fun y => d.b (p.t,p.x,y.val)))
      (p.right.withDensityᵥ (fun y => d.b (p.t,p.x,y.val))) +
  tvGap (p.left.withDensityᵥ (fun y => d.eta (p.t,p.x,y.val) ^ 2))
      (p.right.withDensityᵥ (fun y => d.eta (p.t,p.x,y.val) ^ 2)) +
  tvGap (p.left.withDensityᵥ (p.covariance p.left))
      (p.right.withDensityᵥ (p.covariance p.right))

structure Admissible (P : V5.Potential d) : Prop where
  time : p.t ∈ Icc 0 d.T
  first : Integrable (fun y => P.R (p.t,y.val)) p.left
  second : Integrable (fun y => P.R (p.t,y.val)) p.right

theorem ac_left : p.left ≪ p.left + p.right :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)

theorem ac_right : p.right ≪ p.left + p.right :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)

theorem admissible (hp : p.Admissible P) : p.comparison.Admissible P := by
  obtain ⟨h₁,h₂⟩ := density_lawDensity_pair (d := d) hp.first hp.second
  exact ⟨hp.time,h₁,h₂⟩

theorem cost_eq (P : V5.Potential d) : p.comparison.lyapunov P = p.cost P := by
  simp only [comparison, Observation.lyapunov, cost, integral_mul_lawDensity p.ac_left,
    integral_mul_lawDensity p.ac_right]

theorem gap_eq (hp : p.Admissible P) :
    distance p.comparison.ref p.comparison.f p.comparison.g = p.gap := by
  rw [← variation_eq_distance (p.admissible hp).first.integrable
    (p.admissible hp).second.integrable]
  simp only [comparison, gap, tvGap, withDensityᵥ_lawDensity p.ac_left,
    withDensityᵥ_lawDensity p.ac_right]

theorem flux_eq {h β A K : ℝ} (hv : (p.comparison.pair P K).Valid h β A) :
    (p.comparison.pair P 1).fluxGap = p.flux := by
  have he := fluxGap_eq_variations hv.nonneg
    (hv.first.fluxIntegrable hv.control hv.nonneg hv.correlation hv.variance_measurable
      hv.drift_measurable hv.diffusion_measurable hv.correlation_measurable)
    (hv.second.fluxIntegrable hv.control hv.nonneg hv.correlation hv.variance_measurable
      hv.drift_measurable hv.diffusion_measurable hv.correlation_measurable)
  change (p.comparison.pair P K).fluxGap = p.flux
  refine he.trans ?_
  simp only [Observation.pair, comparison, integral_mul_lawDensity p.ac_left,
    integral_mul_lawDensity p.ac_right, withDensityᵥ_mul_lawDensity p.ac_left,
    withDensityᵥ_mul_lawDensity p.ac_right, flux]
  rfl

theorem priceGap_eq {h β A K : ℝ} (hv : (p.comparison.pair P K).Valid h β A) :
    (p.comparison.pair P K).a * (p.comparison.pair P K).varianceGap = p.priceGap := by
  let r := p.comparison.pair P K
  have hf := (hv.first.fluxIntegrable hv.control hv.nonneg hv.correlation
    hv.variance_measurable hv.drift_measurable hv.diffusion_measurable hv.correlation_measurable).price
  have hg := (hv.second.fluxIntegrable hv.control hv.nonneg hv.correlation
    hv.variance_measurable hv.drift_measurable hv.diffusion_measurable hv.correlation_measurable).price
  have he := variation_eq_distance hf hg
  have he' : distance r.ref (fun y => r.a * (r.V y / r.M) * r.f y)
      (fun y => r.a * (r.V y / r.N) * r.g y) = r.a * r.varianceGap := by
    have ha : 0 ≤ r.a := hv.nonneg
    simp only [Pair.varianceGap, distance, mul_assoc, ← mul_sub, abs_mul,
      abs_of_nonneg ha, integral_const_mul]
  refine he'.symm.trans (he.symm.trans ?_)
  simp only [Observation.pair, comparison, integral_mul_lawDensity p.ac_left,
    integral_mul_lawDensity p.ac_right, withDensityᵥ_mul_lawDensity p.ac_left,
    withDensityᵥ_mul_lawDensity p.ac_right]
  rfl

end LawPair

/-- The integrated four-flux estimate for arbitrary conditional probability
laws. The two variation masses are measured on the factor space and then
integrated against the same base measure, typically dt Qₜ(dx). -/
theorem v5_law_flux_stability {X : Type*} [MeasurableSpace X]
    (T : V5.Target d) (B : V5.Bounds P D) {β : ℝ} (hb : B.h < β)
    (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure X) (p : X → LawPair d),
      (∀ᵐ u ∂ν, (p u).Admissible P) →
      Integrable (fun u => (p u).cost P) ν →
      AEStronglyMeasurable (fun u => (p u).gap) ν →
      AEStronglyMeasurable (fun u => (p u).flux) ν →
      Integrable (fun u => (p u).flux) ν ∧
      Integrable (fun u => (p u).gap) ν ∧
      (∫ u, (p u).flux ∂ν) ≤ C * interpolate (fluxExponent B.h β)
        (∫ u, (p u).cost P ∂ν) (∫ u, (p u).gap ∂ν) := by
  obtain ⟨C,hC,h⟩ := v5_integrated_flux_stability (X := X) T B hb htop
  obtain ⟨K,_,hv⟩ := v5_valid_pair T B hb htop
  refine ⟨C,hC,fun ν p ha hi hd hj => ?_⟩
  let o := fun u => (p u).comparison
  have he : ∀ᵐ u ∂ν, (o u).Admissible P := ha.mono fun u hu => (p u).admissible hu
  have ec : (fun u => (o u).lyapunov P) = (fun u => (p u).cost P) :=
    funext fun u => (p u).cost_eq P
  have ed : (fun u => distance (o u).ref (o u).f (o u).g) =ᵐ[ν] (fun u => (p u).gap) :=
    ha.mono fun u hu => (p u).gap_eq hu
  have ej : (fun u => ((o u).pair P 1).fluxGap) =ᵐ[ν] (fun u => (p u).flux) :=
    he.mono fun u hu => (p u).flux_eq (hv _ hu)
  obtain ⟨h₁,h₂,h₃⟩ := h ν o he (ec.symm ▸ hi) (hd.congr ed.symm) (hj.congr ej.symm)
  rw [integral_congr_ae ej, ec, integral_congr_ae ed] at h₃
  exact ⟨h₁.congr ej, h₂.congr ed, h₃⟩

/-- For the price variance alone the power is 1 − 1/β, including the
multiplicative target and allowing distinct normalizing moments. -/
theorem v5_law_price_stability {X : Type*} [MeasurableSpace X]
    (T : V5.Target d) (B : V5.Bounds P D) {β : ℝ} (hb : B.h < β)
    (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure X) (p : X → LawPair d),
      (∀ᵐ u ∂ν, (p u).Admissible P) →
      Integrable (fun u => (p u).cost P) ν →
      AEStronglyMeasurable (fun u => (p u).gap) ν →
      AEStronglyMeasurable (fun u => (p u).priceGap) ν →
      Integrable (fun u => (p u).priceGap) ν ∧
      Integrable (fun u => (p u).gap) ν ∧
      (∫ u, (p u).priceGap ∂ν) ≤ C * interpolate (1-1/β)
        (∫ u, (p u).cost P ∂ν) (∫ u, (p u).gap ∂ν) := by
  obtain ⟨K,hK,hv⟩ := v5_valid_pair T B hb htop
  let A := max 1 T.amax
  have ha : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hk : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨hl,hu,hu',hu''⟩ := fluxExponent_bounds B.one_lt hb
  refine ⟨A * 2 * (3*K)^(1-(1-1/β)),by positivity,fun ν p h hi hd hj => ?_⟩
  refine integrate_estimate ((hl.trans_le hu).trans_le hu') hu'' (by positivity) hj hd hi ?_
  filter_upwards [h] with u hu
  let r := (p u).comparison.pair P K
  have hr : r.Valid B.h β A := hv _ ((p u).admissible hu)
  obtain ⟨hd',hs,_⟩ := distance_bounds hr.control hr.first hr.second
  have he : r.cost = (3*K) * (p u).cost P := by
    rw [← (p u).cost_eq P]
    exact (p u).comparison.pair_cost P K
  have hg : distance r.ref r.f r.g = (p u).gap := (p u).gap_eq hu
  have hp : 0 ≤ (p u).cost P :=
    nonneg_of_mul_nonneg_right (he ▸ (hd'.trans hs) : 0 ≤ (3*K) * (p u).cost P) (by positivity)
  have hvb := normalized_variance_stability hr.control hr.first hr.second
  have hn : 0 ≤ r.varianceGap := integral_nonneg (fun _ => abs_nonneg _)
  rw [← (p u).priceGap_eq hr, ← hg]
  have hcost : distance r.ref r.f r.g ≤ (p u).cost P := by
    let R := fun y : d.I => P.R ((p u).t,y.val)
    have h₁ : Integrable (fun y => R y * r.f y) r.ref :=
      ((p u).admissible hu).first.costInt
    have h₂ : Integrable (fun y => R y * r.g y) r.ref :=
      ((p u).admissible hu).second.costInt
    rw [← (p u).cost_eq P]
    change distance r.ref r.f r.g ≤
      (∫ y, R y * r.f y ∂r.ref) + (∫ y, R y * r.g y ∂r.ref)
    rw [← integral_add h₁ h₂]
    refine integral_mono (hr.first.integrable.sub hr.second.integrable).abs (h₁.add h₂)
      (fun y => ?_)
    change |r.f y - r.g y| ≤ R y * r.f y + R y * r.g y
    have hR : 1 ≤ R y :=
      (P.lower _ hu.time _ y.property).trans (P.upper _ hu.time _ y.property)
    have hf := hr.first.nonneg y
    have hg' := hr.second.nonneg y
    refine le_trans ?_ (add_le_add (le_mul_of_one_le_left hf hR) (le_mul_of_one_le_left hg' hR))
    rw [abs_le]
    constructor <;> linarith
  refine ⟨mul_nonneg hr.nonneg hn,hd',hcost,?_⟩
  have ht := (mul_le_mul_of_nonneg_right hr.upper hn).trans
    (mul_le_mul_of_nonneg_left hvb ha.le)
  refine ht.trans (le_of_eq ?_)
  change A * (2 * interpolate (1-1/β) r.cost (distance r.ref r.f r.g)) = _
  unfold interpolate
  rw [he, Real.mul_rpow (by positivity) hp]
  ring

end
end LSV.Calibration.Comparison
