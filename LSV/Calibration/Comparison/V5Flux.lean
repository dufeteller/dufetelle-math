/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.FluxStability
import LSV.Calibration.V5.Normalization

/-!
# Disintegrated comparison for the coefficients of the V5 calibration theorem

This module uses Romain Dufetelle's DufetelleMath 2.4.0, in particular
the geometric normalization and the bounds of *Exact Calibration of
Local Stochastic Volatility Models*, §2.1–2.2, equations (7), (10) and (11)
(https://doi.org/10.5281/zenodo.25661614).

The base measure can be restricted to any measurable set of dates.
The input from the two laws consists of their disintegrations and
integrable Lyapunov costs. The two conditional moments are outputs.
-/

open MeasureTheory Set Real Filter
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.Comparison
noncomputable section

variable {d : V5.Data} {P : V5.Potential d} {D : V5.Directions d}

/-- A density on the original open factor interval at a time-price pair. -/
structure Density (μ : Measure d.I) (R f : d.I → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ f y
  integrable : Integrable f μ
  unitMass : ∫ y, f y ∂μ = 1
  costInt : Integrable (fun y => R y * f y) μ

def profile (d : V5.Data) (t x : ℝ) (y : d.I) : ℝ := d.normalized (t,x,y.val)

private theorem measurable_profile (d : V5.Data) (t x : ℝ) : Measurable (profile d t x) :=
  d.measurable_normalized.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_subtype_coe))

theorem density_fibre (B : V5.Bounds P D) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x K : ℝ)
    {μ : Measure d.I} {f : d.I → ℝ}
    (F : Density (d := d) μ (fun y => P.R (t,y.val)) f) :
    Fibre μ (profile d t x) (fun y => K * P.R (t,y.val)) f
      (∫ y, profile d t x y * f y ∂μ) := by
  obtain ⟨C,hC,h⟩ := B.normalized_powers B.one_lt B.lt_max
  have hp (y : d.I) : 0 < profile d t x y :=
    div_pos (d.V_pos _ ht _ _ y.property) (d.scale.positive _)
  have he (y : d.I) : profile d t x y ≤ 1 + C * P.R (t,y.val) := by
    have hu : profile d t x y ^ B.h ≤ C * P.R (t,y.val) :=
      (le_add_of_nonneg_right (Real.rpow_nonneg (inv_nonneg.mpr (hp y).le) _)).trans
        (h t ht x y.val y.property)
    rcases le_total (profile d t x y) 1 with hy | hy
    · exact hy.trans (le_add_of_nonneg_right ((Real.rpow_nonneg (hp y).le _).trans hu))
    exact ((Real.self_le_rpow_of_one_le hy B.one_lt.le).trans hu).trans
      (le_add_of_nonneg_left zero_le_one)
  have hi : Integrable (fun y => profile d t x y * f y) μ := by
    refine (F.integrable.add (F.costInt.const_mul C)).mono_nonneg
      ((measurable_profile d t x).aemeasurable.mul F.integrable.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun y => mul_nonneg (hp y).le (F.nonneg y)) (ae_of_all _ fun y => ?_)
    simpa only [add_mul, one_mul, mul_assoc, Pi.add_apply] using
      mul_le_mul_of_nonneg_right (he y) (F.nonneg y)
  refine ⟨F.nonneg,F.integrable,F.unitMass,hi,rfl,?_,?_⟩
  · have hn := integral_nonneg (μ := μ) (f := fun y => profile d t x y * f y) fun y => mul_nonneg (hp y).le (F.nonneg y)
    refine lt_of_le_of_ne hn (fun hz => ?_)
    have hz' := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun y => mul_nonneg (hp y).le (F.nonneg y)) hi).mp hz.symm
    have hf : f =ᵐ[μ] 0 := hz'.mono fun y hy => (mul_eq_zero.mp hy).resolve_left (hp y).ne'
    have h₀ := integral_congr_ae hf
    rw [F.unitMass] at h₀
    simp at h₀
  · exact (F.costInt.const_mul K).congr (ae_of_all _ fun y => (mul_assoc _ _ _).symm)

/-- The factor cost multiplier is uniform in time, price and the two laws. -/
theorem v5_bounds (B : V5.Bounds P D) {β : ℝ} (hb : B.h < β)
    (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ Icc 0 d.T, ∀ x : ℝ,
      Bounds (profile d t x) (fun y => K * P.R (t,y.val))
        (fun y => d.b (t,x,y.val)) (fun y => d.eta (t,x,y.val)) B.h β := by
  obtain ⟨A,hA,h⟩ := B.powers β (B.one_lt.trans hb) htop
  let K := 1 + A + 2 * B.C
  have hK : 1 ≤ K := by unfold K; linarith [B.positive]
  refine ⟨K,hK,fun t ht x => ?_⟩
  have hr (y : d.I) : 1 ≤ P.R (t,y.val) :=
    (P.lower _ ht _ y.property).trans (P.upper _ ht _ y.property)
  have he (y : d.I) : (t,x,y.val) ∈ d.domain := ⟨ht,y.property⟩
  refine ⟨B.one_lt, hb, fun y => one_le_mul_of_one_le_of_one_le hK (hr y),
    (fun y => div_pos (d.V_pos _ ht _ _ y.property) (d.scale.positive _)), ?_, ?_⟩
  · intro y z
    have hg := d.gap_bounds (he z)
    have hv : 0 < d.ratio (t,x,y.val) z.val :=
      div_pos (d.V_pos _ ht _ _ y.property) (d.V_pos _ ht _ _ z.property)
    have hy := d.gap_bounds (he y)
    have hu := Real.rpow_le_rpow hv.le (le_div_self hv.le hg.1 hg.2)
      (zero_lt_one.trans (B.one_lt.trans hb)).le
    have hw := (le_add_of_nonneg_left (Real.rpow_nonneg
      (mul_nonneg hy.1.le (sq_nonneg _)) (-β))).trans (h (t,x,y.val) (he y) z.val z.property)
    unfold profile
    rw [d.normalized_ratio, ← mul_add]
    exact (hu.trans hw).trans (mul_le_mul_of_nonneg_right
      (by unfold K; linarith [B.positive]) (by linarith [hr y,hr z]))
  · intro y
    have hu := B.growth _ (he y) _ y.property
    apply hu.trans
    change B.C * (P.R (t,y.val)+P.R (t,y.val)) ≤ K * P.R (t,y.val)
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold K; linarith) (zero_le_one.trans (hr y))

/-- Data for two conditional laws sharing a base point. No distinguished
law is used to normalize the other one. -/
structure Observation (d : V5.Data) where
  t : ℝ
  x : ℝ
  ref : Measure d.I
  f : d.I → ℝ
  g : d.I → ℝ

namespace Observation

variable (o : Observation d)

def pair (P : V5.Potential d) (K : ℝ) : Pair d.I where
  ref := o.ref
  a := d.a (o.t,o.x)
  V := profile d o.t o.x
  R := fun y => K * P.R (o.t,y.val)
  b := fun y => d.b (o.t,o.x,y.val)
  η := fun y => d.eta (o.t,o.x,y.val)
  ρ := fun y => d.rho (o.t,o.x,y.val)
  f := o.f
  g := o.g
  M := ∫ y, profile d o.t o.x y * o.f y ∂o.ref
  N := ∫ y, profile d o.t o.x y * o.g y ∂o.ref

def lyapunov (P : V5.Potential d) :=
  (∫ y, P.R (o.t,y.val) * o.f y ∂o.ref) + (∫ y, P.R (o.t,y.val) * o.g y ∂o.ref)

structure Admissible (P : V5.Potential d) : Prop where
  time : o.t ∈ Icc 0 d.T
  first : Density (d := d) o.ref (fun y => P.R (o.t,y.val)) o.f
  second : Density (d := d) o.ref (fun y => P.R (o.t,y.val)) o.g

theorem pair_cost (P : V5.Potential d) (K : ℝ) :
    (o.pair P K).cost = (3*K) * o.lyapunov P := by
  change 3 * ((∫ y, K * P.R (o.t,y.val) * o.f y ∂o.ref) +
    (∫ y, K * P.R (o.t,y.val) * o.g y ∂o.ref)) = _
  unfold lyapunov
  simp only [mul_assoc, integral_const_mul, mul_add]

end Observation

theorem v5_valid_pair (T : V5.Target d) (B : V5.Bounds P D) {β : ℝ} (hb : B.h < β)
    (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ o : Observation d, o.Admissible P →
      (o.pair P K).Valid B.h β (max 1 T.amax) := by
  obtain ⟨K,hK,h⟩ := v5_bounds B hb htop
  refine ⟨K,hK,fun o ho => ?_⟩
  have ht := T.bounds o.t ho.time o.x
  have he : Measurable (fun y : d.I => (o.t,o.x,y.val)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_subtype_coe)
  exact ⟨density_fibre B ho.time o.x K ho.first, density_fibre B ho.time o.x K ho.second,
    h o.t ho.time o.x, T.amin_pos.le.trans ht.1, ht.2.trans (le_max_right _ _),
    fun y => (d.correlation _ ho.time _ _ y.property).le,
    measurable_profile d o.t o.x, d.mb.comp he, d.meta'.comp he, d.mrho.comp he⟩

/-- **Integrated V5 flux estimate.** The same coefficient works for every
base measure and every admissible family of pairs. For example take
the base to be time and price with the common calibrated price law.
Measurability of the two discrepancies is explicit because no measurable
structure on families of dominating measures is imposed here. -/
theorem v5_integrated_flux_stability {X : Type*} [MeasurableSpace X]
    (T : V5.Target d) (B : V5.Bounds P D) {β : ℝ} (hb : B.h < β)
    (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure X) (p : X → Observation d),
      (∀ᵐ x ∂ν, (p x).Admissible P) →
      Integrable (fun x => (p x).lyapunov P) ν →
      AEStronglyMeasurable (fun x => distance (p x).ref (p x).f (p x).g) ν →
      AEStronglyMeasurable (fun x => ((p x).pair P 1).fluxGap) ν →
      Integrable (fun x => ((p x).pair P 1).fluxGap) ν ∧
      Integrable (fun x => distance (p x).ref (p x).f (p x).g) ν ∧
      (∫ x, ((p x).pair P 1).fluxGap ∂ν) ≤ C * interpolate (fluxExponent B.h β)
        (∫ x, (p x).lyapunov P ∂ν)
        (∫ x, distance (p x).ref (p x).f (p x).g ∂ν) := by
  obtain ⟨K,hK,h⟩ := v5_valid_pair T B hb htop
  let α := fluxExponent B.h β
  let A := max 1 T.amax
  have hA : 1 ≤ A := le_max_left _ _
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨5*A * (3*K)^(1-α), by positivity, fun ν p hv hi hd hj => ?_⟩
  let r := fun x => (p x).pair P K
  have hr : ∀ᵐ x ∂ν, (r x).Valid B.h β A := hv.mono fun x hx => h _ hx
  have eq : (fun x => (r x).cost) = (fun x => 3*K * (p x).lyapunov P) :=
    funext fun x => (p x).pair_cost P K
  have hc : Integrable (fun x => (r x).cost) ν := by rw [eq]; exact hi.const_mul _
  have hp : 0 ≤ ∫ x, (p x).lyapunov P ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hr] with x hx
    have hu := (distance_bounds hx.control hx.first hx.second).2.2
    change 1 ≤ ((p x).pair P K).cost at hu
    rw [Observation.pair_cost] at hu
    exact nonneg_of_mul_nonneg_right (zero_le_one.trans hu) (by positivity)
  obtain ⟨h₁,h₂,he⟩ := integrated_flux_stability r B.one_lt hb hA hr hc hd hj
  refine ⟨h₁,h₂,he.trans ?_⟩
  change 5*A * interpolate α (∫ x, (r x).cost ∂ν)
      (∫ x, (r x).discrepancy ∂ν) ≤ 5*A*(3*K)^(1-α) *
        interpolate α (∫ x, (p x).lyapunov P ∂ν) (∫ x, (r x).discrepancy ∂ν)
  unfold interpolate
  rw [eq,integral_const_mul,Real.mul_rpow (by positivity) hp]
  exact le_of_eq (by ring)

/-- Concrete base of time and price, with a single dominating factor
measure. The base measure itself can vary freely. -/
def observation (μ : Measure d.I) (f g : (ℝ × ℝ) × d.I → ℝ)
    (u : ℝ × ℝ) : Observation d :=
  ⟨u.1,u.2,μ,fun y => f (u,y),fun y => g (u,y)⟩

theorem measurable_flux (P : V5.Potential d) (μ : Measure d.I) [SFinite μ]
    {f g : (ℝ × ℝ) × d.I → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun u => ((observation (d := d) μ f g u).pair P 1).fluxGap) := by
  let e (w : (ℝ × ℝ) × d.I) := (w.1.1,w.1.2,w.2.val)
  have he : Measurable e := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))
  let v := d.normalized ∘ e
  have hv : Measurable v := d.measurable_normalized.comp he
  let m (j : (ℝ × ℝ) × d.I → ℝ) (u : ℝ × ℝ) := ∫ y, v (u,y) * j (u,y) ∂μ
  have hm {j : (ℝ × ℝ) × d.I → ℝ} (hj : Measurable j) : Measurable (m j) :=
    (hv.mul hj).stronglyMeasurable.integral_prod_right' (ν := μ) |>.measurable
  let F (z : (ℝ × ℝ) × d.I) :=
    fluxCost (d.a z.1) (fun y => v (z.1,y)) (fun y => d.b (e (z.1,y)))
      (fun y => d.eta (e (z.1,y))) (fun y => d.rho (e (z.1,y)))
      (fun y => f (z.1,y)) (fun y => g (z.1,y)) (m f z.1) (m g z.1) z.2
  have hb := d.mb.comp he
  have hη := d.meta'.comp he
  have hr := d.mrho.comp he
  have ha := d.ma
  have hm₁ := hm hf
  have hm₂ := hm hg
  have hF : Measurable F := by
    unfold F fluxCost
    simp only [Prod.mk.eta]
    fun_prop
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Concrete form of (54) with jointly measurable densities. Here the
outer variable is the time-price pair, and all four conditional fluxes
are formed with the actual coefficients of the V5 data. -/
theorem v5_density_flux_stability (T : V5.Target d) (B : V5.Bounds P D) {β : ℝ}
    (hb : B.h < β) (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (ℝ × ℝ)) (μ : Measure d.I) [SFinite μ]
      (f g : (ℝ × ℝ) × d.I → ℝ), Measurable f → Measurable g →
      (∀ᵐ u ∂ν, (observation (d := d) μ f g u).Admissible P) →
      Integrable (fun u => (observation (d := d) μ f g u).lyapunov P) ν →
      Integrable (fun u => ((observation (d := d) μ f g u).pair P 1).fluxGap) ν ∧
      (∫ u, ((observation (d := d) μ f g u).pair P 1).fluxGap ∂ν) ≤
        C * interpolate (fluxExponent B.h β)
          (∫ u, (observation (d := d) μ f g u).lyapunov P ∂ν)
          (∫ u, ∫ y, |f (u,y) - g (u,y)| ∂μ ∂ν) := by
  obtain ⟨C,hC,h⟩ := v5_integrated_flux_stability (X := ℝ × ℝ) T B hb htop
  refine ⟨C,hC,fun ν μ _ f g hf hg he hi => ?_⟩
  have hd : Measurable (fun u => ∫ y, |f (u,y) - g (u,y)| ∂μ) :=
    ((continuous_abs.measurable.comp (hf.sub hg)).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have ht := h ν (observation (d := d) μ f g) he hi hd.aestronglyMeasurable
    (measurable_flux P μ hf hg).aestronglyMeasurable
  exact ⟨ht.1,ht.2.2⟩

end
end LSV.Calibration.Comparison
