/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Core

/-!
# Passing unbounded columns to the limit

Transfer the unbounded part of each observable to the density before
testing strong convergence. The mixed column becomes a bounded multiple
of the geometric mean of the two diffusion fluxes.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

theorem Strong.plus {m : Measure Cylinder} {gn : ℕ → Cylinder → ℝ} {g : Cylinder → ℝ}
    (h : Strong m pn p) (h' : Strong m gn g) :
    Strong m (fun n z => pn n z + gn n z) (fun z => p z + g z) := by
  refine ⟨h.1.add h'.1, fun n => (h.2.1 n).add (h'.2.1 n),?_⟩
  apply squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _)
    (g := fun n => (∫ z, |pn n z - p z| ∂m) + ∫ z, |gn n z - g z| ∂m)
    _ (by simpa only [add_zero] using h.2.2.add h'.2.2)
  intro n
  have hi : Integrable (fun z => |pn n z - p z|) m := ((h.2.1 n).sub h.1).abs
  have hj : Integrable (fun z => |gn n z - g z|) m := ((h'.2.1 n).sub h'.1).abs
  rw [← integral_add hi hj]
  apply integral_mono (((h.2.1 n).fun_add (h'.2.1 n)).sub (h.1.fun_add h'.1)).abs
    (((h.2.1 n).sub h.1).abs.add ((h'.2.1 n).sub h'.1).abs)
  intro z
  change |pn n z + gn n z - (p z + g z)| ≤ |pn n z - p z| + |gn n z - g z|
  rw [add_sub_add_comm]
  exact abs_add_le _ _

theorem Strong.replace {m : Measure Cylinder} {gn : ℕ → Cylinder → ℝ} {g : Cylinder → ℝ}
    (h : Strong m pn p) (he : p =ᵐ[m] g) (hn : ∀ n, pn n =ᵐ[m] gn n) :
    Strong m gn g := by
  refine ⟨h.1.congr he, fun n => (h.2.1 n).congr (hn n),h.2.2.congr' ?_⟩
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  filter_upwards [he,hn n] with z hz hz'
  rw [hz,hz']

namespace PlaneTest

def contribution (f : PlaneTest d) (p : Cylinder → ℝ) (j : FluxKind) (z : Cylinder) :=
  f.col j (point z) * d.current p j z

def rate (f : PlaneTest d) (_B : Bounds P D) (_A : Target d) (p : Cylinder → ℝ) (t : ℝ) :=
  d.total (f.contribution p .physical) t + d.total (f.contribution p .calibrated) t +
    d.total (f.contribution p .mixed) t

theorem mixed (f : PlaneTest d) (A : Target d) (p : Cylinder → ℝ) {z : Cylinder}
    (hz : point z ∈ d.domain) : f.dx.dy.φ (point z).2 * d.mixedFlux p z =
      f.contribution p .mixed z := by
  have ha : 0 ≤ d.a z.1 := A.amin_pos.le.trans (A.bounds _ hz.1 z.1.2).1
  have hy : 0 < d.eta (point z) := d.eta_pos _ hz.1 _ _ hz.2
  rw [Model.mixedFlux,Model.priceFlux,Model.factorFlux,sqrt_mul ha,
    sqrt_mul (sq_nonneg _),sqrt_sq hy.le]
  change _ = d.rho (point z) * d.eta (point z) * sqrt (d.a z.1) * f.dx.dy.φ (point z).2 *
    (sqrt (p z) * sqrt (d.calibrated p z))
  ring

end PlaneTest

theorem DensityLimit.plane_strong (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) (f : PlaneTest d) (j : FluxKind) :
    Strong d.cylinder (fun n => f.contribution (pn n) j) (f.contribution p j) := by
  obtain ⟨hx,hb,hy,hm⟩ := H.generator_fluxes B A
  have test {u : ℕ → Cylinder → ℝ} {v : Cylinder → ℝ} (h : Strong d.cylinder u v)
      (g : PlaneTest d) (c : ℝ) :
      Strong d.cylinder (fun n z => (c * g.φ (point z).2) * u n z)
        (fun z => (c * g.φ (point z).2) * v z) := by
    refine h.bounded _ (measurable_const.mul (g.φ.property.1.continuous.measurable.comp
      (measurable_snd.comp measurable_point))) (K := |c| * ‖g.bounded‖) (ae_of_all _ fun z => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (g.bounded.norm_coe_le_norm _) (abs_nonneg _)
  cases j with
  | physical =>
    refine ((test hb f.dy 1).plus (test hy f.dy.dy (1/2))).replace ?_ (fun n => ?_)
    all_goals
      apply ae_of_all
      intro z
      simp only [PlaneTest.contribution,PlaneTest.col,Model.current,Model.driftFlux,Model.factorFlux]
      ring
  | calibrated =>
    refine ((test hx f.dx.dx (1/2)).plus (test hx f.dx (-(1/2)))).replace ?_ (fun n => ?_)
    all_goals
      apply ae_of_all
      intro z
      simp only [PlaneTest.contribution,PlaneTest.col,Model.current,Model.priceFlux,point]
      ring
  | mixed =>
    refine (test hm f.dx.dy 1).replace ?_ (fun n => ?_)
    all_goals
      filter_upwards [d.ae_domain] with z hz
      rw [one_mul]
      exact f.mixed A _ hz

theorem DensityLimit.plane_column (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) (f : PlaneTest d) (j : FluxKind) :
    IntegrableOn (d.total (f.contribution p j)) (Icc 0 d.T) ∧
    (∀ n, IntegrableOn (d.total (f.contribution (pn n) j)) (Icc 0 d.T)) ∧
    TendstoUniformlyOn (fun n t => ∫ s in Ioc 0 t, d.total (f.contribution (pn n) j) s)
      (fun t => ∫ s in Ioc 0 t, d.total (f.contribution p j) s) atTop (Icc 0 d.T) := by
  have hc := H.plane_strong B A f j
  exact ⟨d.total_integrable hc.1,fun n => d.total_integrable (hc.2.1 n),hc.primitive⟩

private theorem three_integrals {T t : ℝ} (ht : t ∈ Icc 0 T)
    {f g h : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T))
    (hh : IntegrableOn h (Icc 0 T)) :
    (∫ s in Ioc 0 t, f s) + (∫ s in Ioc 0 t, g s) + (∫ s in Ioc 0 t, h s) =
      ∫ s in Ioc 0 t, f s + g s + h s := by
  have hs : Ioc 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
  rw [← integral_add (hf.mono_set hs) (hg.mono_set hs)]
  exact (integral_add ((hf.mono_set hs).add (hg.mono_set hs)) (hh.mono_set hs)).symm

theorem DensityLimit.plane_rates (H : DensityLimit P pn p) (B : Bounds P D)
    (A : Target d) (f : PlaneTest d) :
    IntegrableOn (f.rate B A p) (Icc 0 d.T) ∧
    (∀ n, IntegrableOn (f.rate B A (pn n)) (Icc 0 d.T)) ∧
    TendstoUniformlyOn (fun n t => ∫ s in Ioc 0 t, f.rate B A (pn n) s)
      (fun t => ∫ s in Ioc 0 t, f.rate B A p s) atTop (Icc 0 d.T) := by
  obtain ⟨hf,hfn,hf'⟩ := H.plane_column B A f .physical
  obtain ⟨hg,hgn,hg'⟩ := H.plane_column B A f .calibrated
  obtain ⟨hh,hhn,hh'⟩ := H.plane_column B A f .mixed
  refine ⟨(hf.add hg).add hh,fun n => ((hfn n).add (hgn n)).add (hhn n),?_⟩
  refine (((hf'.add hg').add hh').congr_right ?_).congr ?_
  · exact fun _ ht => three_integrals ht hf hg hh
  · exact Eventually.of_forall fun n _ ht => three_integrals ht (hfn n) (hgn n) (hhn n)

end
end LSV.Interval
