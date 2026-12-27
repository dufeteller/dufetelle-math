/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainPulse

/-!
# Averages and oscillation for finitely many masses with a shared denominator
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain.Many
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {c d t x y δ K L M : ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {f : ι → ℝ → ℝ} {g u v : ℝ → ℝ} {h : ℝ → ι → ℝ}
  {A : ℝ → (ι → ℝ) → ℝ} {C : ℝ} {s E : ℝ → ℝ}


structure Ratios (a b : ι → ℝ) (f : ι → ℝ → ℝ) (g : ℝ → ℝ) (h : ℝ → ι → ℝ) : Prop where
  each : ∀ i, Ratio (a i) (b i) (f i) g (fun x => h x i)

def averages (δ : ℝ) (f : ι → ℝ → ℝ) (g : ℝ → ℝ) (y : ℝ) (i : ι) :=
  avg δ (f i) g y

namespace Ratios
variable (H : Ratios a b f g h)
include H

omit [Fintype ι] in
theorem meas (δ : ℝ) : Measurable (averages δ f g) :=
  Measurable.of_eval fun i => (H.each i).meas δ

omit [Fintype ι] in
theorem hc : Continuous h := continuous_pi fun i => (H.each i).hc

omit [Fintype ι] in
theorem range (x : ℝ) : h x ∈ Icc a b :=
  ⟨fun i => ((H.each i).range x).1,fun i => ((H.each i).range x).2⟩

omit [Fintype ι] in
theorem inside (hd : 0 < δ) (y : ℝ) : averages δ f g y ∈ Icc a b :=
  ⟨fun i => ((H.each i).inside hd y).1, fun i => ((H.each i).inside hd y).2⟩

theorem close (hd : 0 < δ) (hy : |x-y| ≤ δ)
    (hu : ∀ z, |z-x| ≤ 2*δ → ‖h z-h x‖ ≤ M) :
    ‖averages δ f g y - h x‖ ≤ M := by
  have hm := (norm_nonneg _).trans (hu x (by rw [sub_self,abs_zero]; positivity))
  apply (pi_norm_le_iff_of_nonneg hm).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (H.each i).close hd hy fun z hz => (Real.norm_eq_abs _).symm.trans_le
    ((norm_le_pi_norm (h z-h x) i).trans (hu z hz))

end Ratios

structure Mult (a b : ι → ℝ) (K L : ℝ) (A : ℝ → (ι → ℝ) → ℝ) : Prop where
  pos : 0 < L
  meas : Measurable (Function.uncurry A)
  bound : ∀ y, ∀ z ∈ Icc a b, |A y z| ≤ L
  zero : ∀ y, K < |y| → ∀ z ∈ Icc a b, A y z = 0
  lip : ∀ x y, ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, |A y z - A x w| ≤ L*(|x-y|+‖z-w‖)

def weight (A : ℝ → (ι → ℝ) → ℝ) (δ : ℝ) (f : ι → ℝ → ℝ) (g : ℝ → ℝ) (y : ℝ) := A y (averages δ f g y)
def approx (A : ℝ → (ι → ℝ) → ℝ) (δ : ℝ) (f : ι → ℝ → ℝ) (g : ℝ → ℝ) :=
  spread (scalarScaledBump δ) (weight A δ f g)
def slope (A : ℝ → (ι → ℝ) → ℝ) (δ : ℝ) (f : ι → ℝ → ℝ) (g : ℝ → ℝ) :=
  spread (deriv (scalarScaledBump δ)) (weight A δ f g)

namespace Ratios
variable {A : ℝ → (ι → ℝ) → ℝ} (H : Ratios a b f g h) (V : Mult a b K L A)
include H V

theorem integrable (hd : 0 < δ) : Integrable (weight A δ f g) := by
  have hm : Measurable (weight A δ f g) := V.meas.comp (measurable_id.prodMk (H.meas δ))
  have hi : IntegrableOn (weight A δ f g) (Icc (-K) K) :=
    Integrable.of_bound hm.aestronglyMeasurable L (ae_of_all _ fun y =>
      V.bound y _ (H.inside hd y))
  apply (hi.integrable_indicator measurableSet_Icc).congr
  exact ae_of_all _ fun y => by
    by_cases hy : y ∈ Icc (-K) K
    · exact indicator_of_mem hy _
    rw [indicator_of_notMem hy]
    exact (V.zero _ (lt_of_not_ge (mt abs_le.mp hy)) _ (H.inside hd y)).symm

theorem osc (hd : 0 < δ) (hy : |x-y| ≤ δ)
    (hu : ∀ z, |z-x| ≤ 2*δ → ‖h z-h x‖ ≤ M) :
    |weight A δ f g y-A x (h x)| ≤ L*(δ+M) :=
  (V.lip _ _ _ (H.inside hd y) _ (H.range x)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hy (H.close hd hy hu)) V.pos.le)

theorem approx_limit (x : ℝ) :
    Tendsto (fun n => approx A (Flux.radius n) f g x) atTop (𝓝 (A x (h x))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hL := V.pos
  let e := ε/(4*L)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨r,hr,hc⟩ := Metric.continuousAt_iff.mp (H.hc.continuousAt (x := x)) e he
  filter_upwards [Flux.radius_limit.eventually (gt_mem_nhds he),
    Flux.radius_limit.eventually (gt_mem_nhds (half_pos hr))] with n hn hm
  have hd := Flux.radius_pos n
  have hw := center (scalarScaledBump_smooth _).continuous (bump_compact hd)
    (H.integrable V hd) x (A x (h x))
  rw [scalarScaledBump_mass _ hd,one_mul] at hw
  rw [Real.dist_eq,approx,← hw]
  refine lt_of_le_of_lt (average_bound (L := L*(Flux.radius n+e)) hd fun y hy =>
    H.osc V hd hy fun z hz => ?_) ?_
  · simpa only [dist_eq_norm] using (hc (x := z) (by rw [Real.dist_eq]; linarith)).le
  have : L*e = ε/4 := by unfold e; field_simp
  nlinarith [mul_lt_mul_of_pos_left hn hL]

end Ratios

end Chain.Many
end
end LSV.Calibration.CIR
