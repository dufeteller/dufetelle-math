/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentSpatialNorms

/-! The physical tangent currents and their spatial L² estimates. -/

open MeasureTheory Set LSV
open scoped ENNReal ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

/-- The multiplier of the crossed tangent flux. -/
def tangentMixedMultiplier (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  d.rho z * Real.sqrt (d.aw z) * d.eta z.2

/-- The smooth weight used to test the tangent equation. -/
def tangentInverseFibreDensity (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  d.q z.1 / d.p z

/-- The tangent current in the price coordinate, including the crossed flux. -/
def tangentPriceCurrent (d : TorusLSVData) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  let k := tangentMomentKernel d.Ly d.p d.V
  let T := tangentDiagonalProfile d.Ly d.aw d.p k u
  let S := tangentCrossedProfile d.Ly (tangentMixedMultiplier d) d.p k u
  (partialX T z + T z) / 2 + partialY S z

/-- The tangent current in the factor coordinate. -/
def tangentFactorCurrent (d : TorusLSVData) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partialY (fun w : ℝ × ℝ => d.eta w.2 ^ 2 * u w) z / 2 - d.b z.2 * u z

/-- The price current's principal part, with the conditional mean of the
price derivative removed. -/
def tangentPrincipalPriceCurrent (d : TorusLSVData) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  let k := tangentMomentKernel d.Ly d.p d.V
  d.aw z / 2 * (partialX u z - d.p z * marginal d.Ly (fun w => k w * partialX u w) z.1) +
    tangentMixedMultiplier d z * partialY u z

/-- The principal part of the factor current. -/
def tangentPrincipalFactorCurrent (d : TorusLSVData) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  d.eta z.2 ^ 2 / 2 * partialY u z

def tangentPriceRemainderMultiplier (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  (partialX d.aw z + d.aw z) / 2 + partialY (tangentMixedMultiplier d) z

def tangentPriceRemainderMeanMultiplier (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  (partialX d.P z + d.P z + partialY (fun w => tangentMixedMultiplier d w * d.p w) z) / 2

def tangentFactorRemainderMultiplier (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  partialY (fun w : ℝ × ℝ => d.eta w.2 ^ 2) z / 2 - d.b z.2

/-- Smoothness and periodicity of the inverse reference conditional density
and of the two physical tangent currents. These properties follow from the
primitive reference fields and the smooth periodic perturbation. -/
theorem tangent_torus_current_regularity (d : TorusLSVData) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u d.Lx d.Ly) :
    let k := tangentMomentKernel d.Ly d.p d.V
    let C := fun z : ℝ × ℝ => d.rho z * Real.sqrt (d.aw z) * d.eta z.2
    let g := fun z : ℝ × ℝ => d.q z.1 / d.p z
    let T := tangentDiagonalProfile d.Ly d.aw d.p k u
    let S := tangentCrossedProfile d.Ly C d.p k u
    let X := fun z => (partialX T z + T z) / 2 + partialY S z
    let Y := fun z => partialY (fun w : ℝ × ℝ => d.eta w.2 ^ 2 * u w) z / 2 - d.b z.2 * u z
    (ContDiff ℝ ∞ k ∧ PeriodicXY k d.Lx d.Ly) ∧
      (ContDiff ℝ ∞ g ∧ PeriodicXY g d.Lx d.Ly) ∧
      (ContDiff ℝ ∞ X ∧ PeriodicXY X d.Lx d.Ly) ∧
      (ContDiff ℝ ∞ Y ∧ PeriodicXY Y d.Lx d.Ly) := by
  intro k C g T S X Y
  let ℓ := tangentMomentDirection d.Ly k u
  let A := fun w : ℝ × ℝ => d.eta w.2 ^ 2 * u w
  have sk : ContDiff ℝ ∞ k := (d.smooth_w.sub contDiff_const).div
    (d.smooth_q.comp contDiff_fst) fun z => (d.q_pos z.1).ne'
  have pk : PeriodicXY k d.Lx d.Ly :=
    (d.per_w.map (· - 1)).div (periodic_liftX _ _ _ d.per_q)
  have sC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have pC : PeriodicXY C d.Lx d.Ly :=
    (d.per_rho.mul (d.per_aw.map Real.sqrt)).mul (periodic_liftY _ _ _ d.per_eta)
  have sℓ : ContDiff ℝ ∞ ℓ := smooth_marginal _ _ (sk.mul su)
  have pℓ : Function.Periodic ℓ d.Lx := periodic_marginal _ _ _ (pk.mul pu).1
  have pℓx : PeriodicXY (liftX ℓ) d.Lx d.Ly := periodic_liftX _ _ _ pℓ
  have sT : ContDiff ℝ ∞ T := (d.smooth_aw.mul su).sub
    ((d.smooth_aw.mul d.sp).mul (sℓ.comp contDiff_fst))
  have pT : PeriodicXY T d.Lx d.Ly :=
    (d.per_aw.mul pu).map₂ ((d.per_aw.mul d.per_p).mul pℓx) (· - ·)
  have sS : ContDiff ℝ ∞ S := (sC.mul su).sub
    (((sC.mul d.sp).div_const 2).mul (sℓ.comp contDiff_fst))
  have pS : PeriodicXY S d.Lx d.Ly :=
    (pC.mul pu).map₂ (((pC.mul d.per_p).map (· / 2)).mul pℓx) (· - ·)
  have sA : ContDiff ℝ ∞ A := ((d.seta.comp contDiff_snd).pow 2).mul su
  have pA : PeriodicXY A d.Lx d.Ly := ((periodic_liftY _ _ _ d.per_eta).map (· ^ 2)).mul pu
  refine ⟨⟨sk, pk⟩, ⟨(d.smooth_q.comp contDiff_fst).div d.sp fun z => (d.pp z).ne',
    (periodic_liftX _ _ _ d.per_q).div d.per_p⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (((smooth_partialX T sT).add sT).div_const 2).add (smooth_partialY S sS)
  · exact (((periodicXY_partialX T _ _ sT pT).add pT).map (· / 2)).add
      (periodicXY_partialY S _ _ sS pS)
  · exact ((smooth_partialY A sA).div_const 2).sub ((d.sb.comp contDiff_snd).mul su)
  · exact ((periodicXY_partialY A _ _ sA pA).map (· / 2)).map₂
      ((periodic_liftY _ _ _ d.per_b).mul pu) (· - ·)

/-- The factor average of the price current closes on the scalar marginal.
The mixed flux drops out by periodicity in the factor coordinate. -/
theorem tangentPriceCurrent_marginal (d : TorusLSVData) (u : ℝ × ℝ → ℝ)
    (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u d.Lx d.Ly) :
    let W := fun x => d.a x * marginal d.Ly u x
    marginal d.Ly (tangentPriceCurrent d u) = fun x => (deriv W x + W x) / 2 := by
  intro W
  let k := tangentMomentKernel d.Ly d.p d.V
  let C := tangentMixedMultiplier d
  let T := tangentDiagonalProfile d.Ly d.aw d.p k u
  let S := tangentCrossedProfile d.Ly C d.p k u
  have hk : ContDiff ℝ ∞ k := (tangent_torus_current_regularity d u su pu).1.1
  have pk : PeriodicXY k d.Lx d.Ly := (tangent_torus_current_regularity d u su pu).1.2
  have cC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have pC : PeriodicXY C d.Lx d.Ly :=
    (d.per_rho.mul (d.per_aw.map Real.sqrt)).mul (periodic_liftY _ _ _ d.per_eta)
  have cℓ := smooth_marginal d.Ly _ (hk.mul su)
  have pℓ : PeriodicXY (liftX (tangentMomentDirection d.Ly k u)) d.Lx d.Ly :=
    periodic_liftX _ _ _ (periodic_marginal _ _ _ (pk.mul pu).1)
  have cT : ContDiff ℝ ∞ T :=
    (d.smooth_aw.mul su).sub ((d.smooth_aw.mul d.sp).mul (cℓ.comp contDiff_fst))
  have cS : ContDiff ℝ ∞ S :=
    (cC.mul su).sub (((cC.mul d.sp).div_const 2).mul (cℓ.comp contDiff_fst))
  have pS : PeriodicXY S d.Lx d.Ly :=
    (pC.mul pu).map₂ (((pC.mul d.per_p).map (· / 2)).mul pℓ) (· - ·)
  have ce (x : ℝ) : Continuous (fun y : ℝ => (x,y)) := continuous_const.prodMk continuous_id
  have pf (x : ℝ) : IntegrableOn (fun y => d.V (x,y) * d.p (x,y)) (Icc 0 d.Ly) :=
    ((d.sV.mul d.sp).continuous.comp (ce x)).integrableOn_Icc
  have uf (x : ℝ) : IntegrableOn (fun y => d.V (x,y) * u (x,y)) (Icc 0 d.Ly) :=
    ((d.sV.mul su).continuous.comp (ce x)).integrableOn_Icc
  have ui (x : ℝ) : IntegrableOn (fun y => u (x,y)) (Icc 0 d.Ly) :=
    (su.continuous.comp (ce x)).integrableOn_Icc
  have he : T = tangentPriceFlux d.Ly d.p d.V u d.a := by
    funext z
    rw [tangentPriceFlux_eq_momentDirection _ _ _ _ _ _ _ (ui _) (uf _) (d.q_pos _).ne' (d.r_pos _).ne']
    change d.aw z * u z - d.aw z * d.p z * tangentMomentDirection d.Ly k u z.1 =
      d.aw z * (u z - d.p z * tangentMomentDirection d.Ly k u z.1)
    ring
  have hT : marginal d.Ly T = W := by
    rw [he]
    exact tangentPriceFlux_marginal _ _ _ _ _ pf uf (fun x => (d.q_pos x).ne') (fun x => (d.r_pos x).ne')
  have hd (x : ℝ) : marginal d.Ly (partialX T) x = deriv W x := by
    rw [← hT]
    exact (marginal_derivative _ _ cT x).deriv.symm
  have hS := marginal_partialY_zero d.Ly d.hLy.le S (cS.of_le (by simp)) pS.2
  funext x
  have iT : IntegrableOn (fun y => T (x,y)) (Icc 0 d.Ly) := (cT.continuous.comp (ce x)).integrableOn_Icc
  have iTx : IntegrableOn (fun y => partialX T (x,y)) (Icc 0 d.Ly) :=
    ((smooth_partialX _ cT).continuous.comp (ce x)).integrableOn_Icc
  have iSy : IntegrableOn (fun y => partialY S (x,y)) (Icc 0 d.Ly) :=
    ((smooth_partialY _ cS).continuous.comp (ce x)).integrableOn_Icc
  change (∫ y in Icc 0 d.Ly, (partialX T (x,y) + T (x,y)) / 2 + partialY S (x,y)) = _
  rw [integral_add ((iTx.fun_add iT).div_const 2) iSy, integral_div, integral_add iTx iT]
  change (marginal d.Ly (partialX T) x + marginal d.Ly T x) / 2 + marginal d.Ly (partialY S) x = _
  rw [hd, hT, hS]
  exact add_zero _

/-- A common bound for the coefficients of both currents. The inequalities
are spatial on this slice and may be supplied uniformly along a time family. -/
structure TangentCurrentCoefficientBound (d : TorusLSVData) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  price : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |d.aw z / 2| ≤ B
  mixed : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |tangentMixedMultiplier d z| ≤ B
  mean : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |d.P z / 2| ≤ B
  kernel : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |tangentMomentKernel d.Ly d.p d.V z| ≤ B
  kernel_derivative : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
    |partialX (tangentMomentKernel d.Ly d.p d.V) z| ≤ B
  price_remainder : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |tangentPriceRemainderMultiplier d z| ≤ B
  price_mean_remainder : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
    |tangentPriceRemainderMeanMultiplier d z| ≤ B
  factor : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |d.eta z.2 ^ 2 / 2| ≤ B
  factor_remainder : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |tangentFactorRemainderMultiplier d z| ≤ B

/-- The measured coefficients of the two tangent currents. These are functions
of the reference data, independent of the perturbation. -/
def tangentCurrentCoefficientVector (d : TorusLSVData) (z : ℝ × ℝ) : Fin 9 → ℝ :=
  ![d.aw z / 2, tangentMixedMultiplier d z, d.P z / 2,
    tangentMomentKernel d.Ly d.p d.V z, partialX (tangentMomentKernel d.Ly d.p d.V) z,
    tangentPriceRemainderMultiplier d z, tangentPriceRemainderMeanMultiplier d z,
    d.eta z.2 ^ 2 / 2, tangentFactorRemainderMultiplier d z]

/-- Joint continuity of the spatial coefficients gives one common bound on
the entire compact cylinder. The bound does not depend on a time slice or
on a perturbation. -/
theorem exists_tangent_current_coefficient_bound_on_cylinder (d : ℝ → TorusLSVData) (l r : ℝ)
    (hc : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => tangentCurrentCoefficientVector (d w.1) w.2)
      (Icc l r ×ˢ (Icc 0 1 ×ˢ Icc 0 1))) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc l r, TangentCurrentCoefficientBound (d t) B := by
  obtain ⟨b,hb⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hc
  refine ⟨max b 0, le_max_right _ _, ?_⟩
  intro t ht
  have bound (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (i : Fin 9) :
      |tangentCurrentCoefficientVector (d t) z i| ≤ max b 0 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (tangentCurrentCoefficientVector (d t) z) i).trans ((hb (t,z) ⟨ht,hz⟩).trans (le_max_left _ _))
  exact ⟨le_max_right _ _, fun z hz => bound z hz 0, fun z hz => bound z hz 1,
    fun z hz => bound z hz 2, fun z hz => bound z hz 3, fun z hz => bound z hz 4,
    fun z hz => bound z hz 5, fun z hz => bound z hz 6, fun z hz => bound z hz 7,
    fun z hz => bound z hz 8⟩

/-- Exact current decomposition on the unit torus. The remainders are
controlled by the perturbation, and each whole current is controlled by
the perturbation and its first derivatives. -/
theorem tangent_torus_current_norms (d : TorusLSVData) (hx : d.Lx = 1) (hy : d.Ly = 1)
    (u : ℝ × ℝ → ℝ) (su : ContDiff ℝ ∞ u) (pu : PeriodicXY u 1 1)
    (B : ℝ) (hB : TangentCurrentCoefficientBound d B) :
    let ν := rectangleMeasure 1 1
    let U := lpNorm u 2 ν
    let G := Real.sqrt ((lpNorm (partialX u) 2 ν)^2 + (lpNorm (partialY u) 2 ν)^2)
    let K := Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2)) +
      Real.sqrt (3 * (B^2 + B^2 * B^2)) + B
    ∃ Rx Ry : ℝ × ℝ → ℝ, Continuous Rx ∧ Continuous Ry ∧
      tangentPriceCurrent d u = tangentPrincipalPriceCurrent d u + Rx ∧
      tangentFactorCurrent d u = tangentPrincipalFactorCurrent d u + Ry ∧
      lpNorm Rx 2 ν ≤ K * U ∧ lpNorm Ry 2 ν ≤ K * U ∧
      lpNorm (tangentPriceCurrent d u) 2 ν ≤ K * (U + G) ∧
      lpNorm (tangentFactorCurrent d u) 2 ν ≤ K * (U + G) := by
  intro ν U G K
  let k := tangentMomentKernel d.Ly d.p d.V
  let A := tangentPriceRemainderMultiplier d
  let Q := tangentPriceRemainderMeanMultiplier d
  let D := fun z => d.P z / 2
  let H := tangentFactorRemainderMultiplier d
  let C := tangentMixedMultiplier d
  let Rx := fun z : ℝ × ℝ => A z * u z - Q z * tangentMomentDirection d.Ly k u z.1 -
    D z * marginal d.Ly (fun w => partialX k w * u w) z.1
  let Ry := fun z => H z * u z
  let E := fun z : ℝ × ℝ => d.eta z.2 ^ 2
  have sk := (tangent_torus_current_regularity d u su (by rwa [hx, hy])).1.1
  have sC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have sE : ContDiff ℝ ∞ E := (d.seta.comp contDiff_snd).pow 2
  have cA : Continuous A :=
    ((((smooth_partialX _ d.smooth_aw).add d.smooth_aw).div_const 2).add
      (smooth_partialY _ sC)).continuous
  have cQ : Continuous Q := ((((smooth_partialX _ d.smooth_P).add d.smooth_P).add
    (smooth_partialY _ (sC.mul d.sp))).div_const 2).continuous
  have cD : Continuous D := (d.smooth_P.div_const 2).continuous
  have cH : Continuous H :=
    (((smooth_partialY E sE).div_const 2).sub (d.sb.comp contDiff_snd)).continuous
  have cx := (smooth_partialX u su).continuous
  have cy := (smooth_partialY u su).continuous
  have cm : Continuous (tangentMomentDirection d.Ly k u) := (smooth_marginal _ _ (sk.mul su)).continuous
  have cmx : Continuous (marginal d.Ly (fun w => partialX k w * u w)) :=
    (smooth_marginal _ _ ((smooth_partialX _ sk).mul su)).continuous
  have cRx : Continuous Rx :=
    ((cA.mul su.continuous).sub (cQ.mul (cm.comp continuous_fst))).sub
      (cD.mul (cmx.comp continuous_fst))
  have cRy : Continuous Ry := cH.mul su.continuous
  have eX : tangentPriceCurrent d u = tangentPrincipalPriceCurrent d u + Rx := by
    funext w
    have h := tangent_horizontal_current_decomposition d.Ly d.aw C d.p k u
      (d.smooth_aw.of_le (by simp)) (sC.of_le (by simp)) (d.sp.of_le (by simp))
      (sk.of_le (by simp)) (su.of_le (by simp)) w.1 w.2
    exact h.trans (by
      change d.aw w / 2 * (partialX u w - d.p w * marginal d.Ly (fun z => k z * partialX u z) w.1) +
        C w * partialY u w + A w * u w - Q w * tangentMomentDirection d.Ly k u w.1 -
          D w * marginal d.Ly (fun z => partialX k z * u z) w.1 =
        d.aw w / 2 * (partialX u w - d.p w * marginal d.Ly (fun z => k z * partialX u z) w.1) +
          C w * partialY u w +
          (A w * u w - Q w * tangentMomentDirection d.Ly k u w.1 -
            D w * marginal d.Ly (fun z => partialX k z * u z) w.1)
      ring)
  have eY : tangentFactorCurrent d u = tangentPrincipalFactorCurrent d u + Ry := by
    funext w
    exact tangent_vertical_current_decomposition E (liftY d.b) u
      (sE.of_le (by simp)) (su.of_le (by simp)) w.1 w.2
  have nrx := tangent_horizontal_remainder_norm_torus_of_bounds A Q D k (partialX k) u
    B B B B B cA cQ cD sk.continuous (smooth_partialX _ sk).continuous su.continuous
    hB.price_remainder hB.price_mean_remainder hB.mean hB.kernel hB.kernel_derivative
  have hRx : lpNorm Rx 2 ν ≤ Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2)) * U := by
    simpa only [Rx, tangentMomentDirection, marginal, hy, ν, U, k,
      intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using nrx
  have hRy : lpNorm Ry 2 ν ≤ B * U :=
    tangent_multiplier_norm_rectangle_le 1 1 H u B cH su.continuous hB.nonneg hB.factor_remainder
  have npx := tangent_horizontal_principal_norm_torus_le d.aw C d.p k (partialX u) (partialY u)
    B B B B d.smooth_aw.continuous sC.continuous d.sp.continuous sk.continuous cx cy
    hB.nonneg hB.price hB.mean hB.mixed hB.kernel
  let K₁ := Real.sqrt (3 * (B^2 + B^2 * B^2))
  let K₂ := Real.sqrt (3 * (B^2 + B^2 * B^2 + B^2 * B^2))
  have hK₁ : 0 ≤ K₁ := Real.sqrt_nonneg _
  have hK₂ : 0 ≤ K₂ := Real.sqrt_nonneg _
  have hxG : lpNorm (partialX u) 2 ν ≤ G :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hyG : lpNorm (partialY u) 2 ν ≤ G :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hU : 0 ≤ U := lpNorm_nonneg
  have hPx : lpNorm (tangentPrincipalPriceCurrent d u) 2 ν ≤ (K₁ + B) * G := by
    have hn : lpNorm (tangentPrincipalPriceCurrent d u) 2 ν ≤
        K₁ * lpNorm (partialX u) 2 ν + B * lpNorm (partialY u) 2 ν := by
      unfold tangentPrincipalPriceCurrent
      simpa only [hy, ν, K₁, C, k] using npx
    rw [add_mul]
    exact hn.trans (add_le_add (mul_le_mul_of_nonneg_left hxG hK₁)
      (mul_le_mul_of_nonneg_left hyG hB.nonneg))
  have hPy : lpNorm (tangentPrincipalFactorCurrent d u) 2 ν ≤ B * G :=
    (tangent_multiplier_norm_rectangle_le 1 1 (fun z => d.eta z.2 ^ 2 / 2) (partialY u) B
      (sE.continuous.div_const 2) cy hB.nonneg hB.factor).trans
      (mul_le_mul_of_nonneg_left hyG hB.nonneg)
  have cPx : Continuous (tangentPrincipalPriceCurrent d u) := by
    have c := (smooth_marginal d.Ly _ (sk.mul (smooth_partialX u su))).continuous
    exact ((d.smooth_aw.continuous.div_const 2).mul
      (cx.sub (d.sp.continuous.mul (c.comp continuous_fst)))).add (sC.continuous.mul cy)
  have cPy : Continuous (tangentPrincipalFactorCurrent d u) :=
    (sE.continuous.div_const 2).mul cy
  have hKx : K₂ ≤ K := by
    change K₂ ≤ K₂ + K₁ + B
    linarith only [hK₁, hB.nonneg]
  have hKy : B ≤ K := by
    change B ≤ K₂ + K₁ + B
    linarith only [hK₁, hK₂]
  have hKP : K₁ + B ≤ K := by
    change K₁ + B ≤ K₂ + K₁ + B
    linarith only [hK₂]
  refine ⟨Rx,Ry,cRx,cRy,eX,eY,hRx.trans (mul_le_mul_of_nonneg_right hKx hU),
    hRy.trans (mul_le_mul_of_nonneg_right hKy hU), ?_, ?_⟩
  · rw [eX]
    refine (lpNorm_add_le (g := Rx) (rectangle_continuous_memLp_two 1 1 _ cPx)
      (by norm_num)).trans ((add_le_add hPx hRx).trans ?_)
    change (K₁ + B) * G + K₂ * U ≤ K * (U + G)
    calc
      _ ≤ K * G + K * U := add_le_add
        (mul_le_mul_of_nonneg_right hKP hG) (mul_le_mul_of_nonneg_right hKx hU)
      _ = _ := by ring
  · rw [eY]
    refine (lpNorm_add_le (g := Ry) (rectangle_continuous_memLp_two 1 1 _ cPy)
      (by norm_num)).trans ((add_le_add hPy hRy).trans ?_)
    calc
      B * G + B * U = B * (U + G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKy (add_nonneg hU hG)

end

end DufetelleMath.MathematicalFinance
