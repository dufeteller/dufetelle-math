/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentTorusCurrents
import LSV.PeriodicWeakPairing

/-! Spatial transposition of the two nonlocal calibrated fluxes. -/

open MeasureTheory Set LSV
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

private abbrev Plane := ℝ × ℝ

/-- Two integrals on each fibre commute as scalar factors. This transposes the
rank-one map that subtracts a multiple of the conditional moment variation. -/
theorem rectIntegral_tangentMomentDirection_transpose
    (Lx Ly : ℝ) (F k u : Plane → ℝ) :
    rectIntegral Lx Ly (fun x y => F (x,y) * tangentMomentDirection Ly k u x) =
      rectIntegral Lx Ly (fun x y => (k (x,y) * u (x,y)) * marginal Ly F x) := by
  unfold rectIntegral
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    simp only [integral_mul_const]
    exact mul_comm _ _)

/-- Pairing the price and mixed fluxes against two smooth tests gives the
local terms minus the transpose of their shared fibre moment correction. -/
theorem tangentFluxPairing_eq_transpose (d : TorusLSVData)
    (u α β : Plane → ℝ) (hu : ContDiff ℝ ∞ u) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (pu : PeriodicXY u d.Lx d.Ly) :
    let c := d.aw
    let C := tangentMixedMultiplier d
    let k := tangentMomentKernel d.Ly d.p d.V
    let T := tangentDiagonalProfile d.Ly c d.p k u
    let S := tangentCrossedProfile d.Ly C d.p k u
    let F (z : Plane) := d.p z * (c z * α z + C z * β z / 2)
    rectIntegral d.Lx d.Ly (fun x y => α (x,y) * T (x,y) + β (x,y) * S (x,y)) =
      rectIntegral d.Lx d.Ly (fun x y => u (x,y) *
        (c (x,y) * α (x,y) + C (x,y) * β (x,y) - k (x,y) * marginal d.Ly F x)) := by
  intro c C k T S F
  let A (z : Plane) := u z * (c z * α z + C z * β z)
  let W (z : Plane) := k z * u z
  have hC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have hA : ContDiff ℝ ∞ A := hu.mul ((d.smooth_aw.mul hα).add (hC.mul hβ))
  have hF : ContDiff ℝ ∞ F := d.sp.mul ((d.smooth_aw.mul hα).add ((hC.mul hβ).div_const 2))
  have hk : ContDiff ℝ ∞ k := (tangent_torus_current_regularity d u hu pu).1.1
  have hW : ContDiff ℝ ∞ W := hk.mul hu
  let U (z : Plane) := F z * tangentMomentDirection d.Ly k u z.1
  let V (z : Plane) := W z * marginal d.Ly F z.1
  have hU : Continuous U := hF.continuous.mul ((smooth_marginal _ _ hW).continuous.comp continuous_fst)
  have hV : Continuous V := hW.continuous.mul ((smooth_marginal _ _ hF).continuous.comp continuous_fst)
  let I := rectFunctional d.Lx d.Ly
  let a : C(Plane,ℝ) := ⟨A,hA.continuous⟩
  let b : C(Plane,ℝ) := ⟨U,hU⟩
  let v : C(Plane,ℝ) := ⟨V,hV⟩
  have hb : I b = I v := rectIntegral_tangentMomentDirection_transpose d.Lx d.Ly F k u
  have hleft : rectIntegral d.Lx d.Ly (fun x y => α (x,y) * T (x,y) + β (x,y) * S (x,y)) = I (a-b) := by
    congr 1
    funext x y
    change α (x,y) * T (x,y) + β (x,y) * S (x,y) = A (x,y) - U (x,y)
    dsimp only [T,S,A,U,F,tangentDiagonalProfile,tangentCrossedProfile]
    ring
  have hright : rectIntegral d.Lx d.Ly (fun x y => u (x,y) *
      (c (x,y) * α (x,y) + C (x,y) * β (x,y) - k (x,y) * marginal d.Ly F x)) = I (a-v) := by
    congr 1
    funext x y
    change u (x,y) * (c (x,y) * α (x,y) + C (x,y) * β (x,y) - k (x,y) * marginal d.Ly F x) = A (x,y) - V (x,y)
    dsimp only [A,V,W]
    ring
  rw [hleft,hright,map_sub,map_sub,hb]


/-- The spatial adjoint of the calibrated generator on smooth periodic tests. -/
noncomputable def tangentSpatialAdjoint (d : TorusLSVData) (φ : Plane → ℝ) (z : Plane) : ℝ :=
  let B (z : Plane) := (partialX (partialX φ) z - partialX φ z) / 2
  let C := tangentMixedMultiplier d
  let F (z : Plane) := d.p z * (d.aw z * B z + C z * partialY (partialX φ) z / 2)
  d.aw z * B z + C z * partialY (partialX φ) z +
    d.eta z.2 ^ 2 * partialY (partialY φ) z / 2 + d.b z.2 * partialY φ z -
    tangentMomentKernel d.Ly d.p d.V z * marginal d.Ly F z.1

set_option maxHeartbeats 600000 in
/-- Two integrations by parts and the fibre moment transposition identify
both local drift signs and the half correction in the crossed flux. -/
theorem tangent_divergence_pairing_eq_spatialAdjoint (d : TorusLSVData)
    (u φ : Plane → ℝ) (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (pu : PeriodicXY u d.Lx d.Ly) (pφ : PeriodicXY φ d.Lx d.Ly) :
    rectIntegral d.Lx d.Ly (fun x y => φ (x,y) *
      (partialX (tangentPriceCurrent d u) (x,y) + partialY (tangentFactorCurrent d u) (x,y))) =
      rectIntegral d.Lx d.Ly (fun x y => u (x,y) * tangentSpatialAdjoint d φ (x,y)) := by
  let C := tangentMixedMultiplier d
  let k := tangentMomentKernel d.Ly d.p d.V
  let T := tangentDiagonalProfile d.Ly d.aw d.p k u
  let S := tangentCrossedProfile d.Ly C d.p k u
  let H (z : Plane) := d.eta z.2 ^ 2 * u z
  let J (z : Plane) := d.b z.2 * u z
  let X := tangentPriceCurrent d u
  let Y := tangentFactorCurrent d u
  obtain ⟨⟨hk,pk⟩,_,⟨sX,pX⟩,⟨sY,pY⟩⟩ := tangent_torus_current_regularity d u hu pu
  have sC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have pC : PeriodicXY C d.Lx d.Ly :=
    (d.per_rho.mul (d.per_aw.map Real.sqrt)).mul (periodic_liftY _ _ _ d.per_eta)
  have sl := smooth_marginal d.Ly _ (hk.mul hu)
  have pl : PeriodicXY (liftX (tangentMomentDirection d.Ly k u)) d.Lx d.Ly :=
    periodic_liftX _ _ _ (periodic_marginal _ _ _ (pk.mul pu).1)
  have sT : ContDiff ℝ ∞ T := (d.smooth_aw.mul hu).sub ((d.smooth_aw.mul d.sp).mul (sl.comp contDiff_fst))
  have pT : PeriodicXY T d.Lx d.Ly := (d.per_aw.mul pu).map₂ ((d.per_aw.mul d.per_p).mul pl) (· - ·)
  have sS : ContDiff ℝ ∞ S := (sC.mul hu).sub (((sC.mul d.sp).div_const 2).mul (sl.comp contDiff_fst))
  have pS : PeriodicXY S d.Lx d.Ly := (pC.mul pu).map₂ (((pC.mul d.per_p).map (· / 2)).mul pl) (· - ·)
  have sH : ContDiff ℝ ∞ H := ((d.seta.comp contDiff_snd).pow 2).mul hu
  have pH : PeriodicXY H d.Lx d.Ly := ((periodic_liftY _ _ _ d.per_eta).map (· ^ 2)).mul pu
  have sJ : ContDiff ℝ ∞ J := (d.sb.comp contDiff_snd).mul hu
  let A (z : Plane) := (partialX (partialX φ) z - partialX φ z) / 2
  let B := partialY (partialX φ)
  let F (z : Plane) := d.p z * (d.aw z * A z + C z * B z / 2)
  let K (z : Plane) := u z * (d.aw z * A z + C z * B z - k z * marginal d.Ly F z.1)
  have sφx := smooth_partialX _ hφ
  have sφy := smooth_partialY _ hφ
  have sA : ContDiff ℝ ∞ A := ((smooth_partialX _ sφx).sub sφx).div_const 2
  have sB : ContDiff ℝ ∞ B := smooth_partialY _ sφx
  have sF : ContDiff ℝ ∞ F := d.sp.mul ((d.smooth_aw.mul sA).add ((sC.mul sB).div_const 2))
  have sK : ContDiff ℝ ∞ K := hu.mul (((d.smooth_aw.mul sA).add (sC.mul sB)).sub
    (hk.mul ((smooth_marginal _ _ sF).comp contDiff_fst)))
  let I := rectFunctional d.Lx d.Ly
  let f : C(Plane,ℝ) := ⟨φ,hφ.continuous⟩
  let fx : C(Plane,ℝ) := ⟨partialX φ,sφx.continuous⟩
  let fy : C(Plane,ℝ) := ⟨partialY φ,sφy.continuous⟩
  let fxx : C(Plane,ℝ) := ⟨partialX (partialX φ),(smooth_partialX _ sφx).continuous⟩
  let fyx : C(Plane,ℝ) := ⟨B,sB.continuous⟩
  let fyy : C(Plane,ℝ) := ⟨partialY (partialY φ),(smooth_partialY _ sφy).continuous⟩
  let dx : C(Plane,ℝ) := ⟨partialX X,(smooth_partialX _ sX).continuous⟩
  let dy : C(Plane,ℝ) := ⟨partialY Y,(smooth_partialY _ sY).continuous⟩
  let cx : C(Plane,ℝ) := ⟨X,sX.continuous⟩
  let cy : C(Plane,ℝ) := ⟨Y,sY.continuous⟩
  let P : C(Plane,ℝ) := ⟨T,sT.continuous⟩
  let Px : C(Plane,ℝ) := ⟨partialX T,(smooth_partialX _ sT).continuous⟩
  let Q : C(Plane,ℝ) := ⟨S,sS.continuous⟩
  let Qy : C(Plane,ℝ) := ⟨partialY S,(smooth_partialY _ sS).continuous⟩
  let M : C(Plane,ℝ) := ⟨H,sH.continuous⟩
  let My : C(Plane,ℝ) := ⟨partialY H,(smooth_partialY _ sH).continuous⟩
  let D : C(Plane,ℝ) := ⟨J,sJ.continuous⟩
  let K₀ : C(Plane,ℝ) := ⟨K,sK.continuous⟩
  have eX : I (f * dx) = -I (fx * cx) := smooth_rect_ibp_x d.Lx d.Ly d.hLx φ X hφ sX pφ pX
  have eY : I (f * dy) = -I (fy * cy) := smooth_rect_ibp_y d.Lx d.Ly d.hLy φ Y hφ sY pφ pY
  have eT : I (fx * Px) = -I (fxx * P) := smooth_rect_ibp_x d.Lx d.Ly d.hLx
    (partialX φ) T sφx sT (periodicXY_partialX _ _ _ hφ pφ) pT
  have eS : I (fx * Qy) = -I (fyx * Q) := smooth_rect_ibp_y d.Lx d.Ly d.hLy
    (partialX φ) S sφx sS (periodicXY_partialX _ _ _ hφ pφ) pS
  have eH : I (fy * My) = -I (fyy * M) := smooth_rect_ibp_y d.Lx d.Ly d.hLy
    (partialY φ) H sφy sH (periodicXY_partialY _ _ _ hφ pφ) pH
  have ex : fx * cx = (1/2 : ℝ) • (fx * Px + fx * P) + fx * Qy := by
    ext z
    change partialX φ z * ((partialX T z + T z) / 2 + partialY S z) = _
    change _ = (1/2) * (partialX φ z * partialX T z + partialX φ z * T z) + partialX φ z * partialY S z
    ring
  have ey : fy * cy = (1/2 : ℝ) • (fy * My) - fy * D := by
    ext z
    change partialY φ z * (partialY H z / 2 - J z) = (1/2) * (partialY φ z * partialY H z) - partialY φ z * J z
    ring
  have hend : I ((1/2 : ℝ) • (fxx*P - fx*P) + fyx*Q) = I K₀ := by
    calc
      _ = rectIntegral d.Lx d.Ly (fun x y => A (x,y) * T (x,y) + B (x,y) * S (x,y)) := by
        change rectIntegral d.Lx d.Ly (fun x y =>
          (1/2) * (partialX (partialX φ) (x,y) * T (x,y) - partialX φ (x,y) * T (x,y)) + B (x,y) * S (x,y)) = _
        congr 1
        funext x y
        dsimp only [A]
        ring
      _ = I K₀ := tangentFluxPairing_eq_transpose d u A B hu sA sB pu
  have hleft : rectIntegral d.Lx d.Ly (fun x y => φ (x,y) *
      (partialX X (x,y) + partialY Y (x,y))) = I (f*dx + f*dy) := by
    congr 1
    funext x y
    exact mul_add _ _ _
  have hright : rectIntegral d.Lx d.Ly (fun x y => u (x,y) * tangentSpatialAdjoint d φ (x,y)) =
      I (K₀ + (1/2 : ℝ) • (fyy*M) + fy*D) := by
    congr 1
    funext x y
    change u (x,y) * tangentSpatialAdjoint d φ (x,y) = K (x,y) +
      (1/2) * (partialY (partialY φ) (x,y) * H (x,y)) + partialY φ (x,y) * J (x,y)
    change u (x,y) * (d.aw (x,y) * A (x,y) + C (x,y) * B (x,y) +
      d.eta y ^ 2 * partialY (partialY φ) (x,y) / 2 + d.b y * partialY φ (x,y) - k (x,y) * marginal d.Ly F x) = _
    dsimp only [K,H,J]
    ring
  rw [hleft,hright,map_add,eX,eY,ex,ey]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,eT,eS,eH] at hend ⊢
  linarith only [hend]


/-- The spatial risk density for variation of the local variance alone. -/
noncomputable def tangentLocalVarianceRiskDensity (d : TorusLSVData) (φ : Plane → ℝ) : ℝ → ℝ :=
  marginal d.Ly (fun z => d.p z * (d.w z * ((partialX (partialX φ) z - partialX φ z) / 2) +
    tangentMixedMultiplier d z / (2 * d.a z.1) * partialY (partialX φ) z))

/-- The local variance source tested against a smooth adjoint is the fibre
risk density paired with the variance direction. Both spatial integrations
by parts are on the physical periodic rectangle. -/
theorem tangentLocalVarianceSource_pairing (d : TorusLSVData) (φ : Plane → ℝ) (h : ℝ → ℝ)
    (sφ : ContDiff ℝ ∞ φ) (pφ : PeriodicXY φ d.Lx d.Ly)
    (sh : ContDiff ℝ ∞ h) (ph : Function.Periodic h d.Lx) :
    let F (z : Plane) := d.p z * d.w z * h z.1
    let G (z : Plane) := d.p z * (tangentMixedMultiplier d z / (2 * d.a z.1)) * h z.1
    rectIntegral d.Lx d.Ly (fun x y => φ (x,y) *
      ((partialX (partialX F) (x,y) + partialX F (x,y)) / 2 + partialX (partialY G) (x,y))) =
      ∫ x in Icc 0 d.Lx, h x * tangentLocalVarianceRiskDensity d φ x := by
  intro F G
  let C := tangentMixedMultiplier d
  let Q (z : Plane) := 2 * d.a z.1
  have sC : ContDiff ℝ ∞ C :=
    (d.srho.mul (d.smooth_aw.sqrt fun z => (d.aw_pos z).ne')).mul (d.seta.comp contDiff_snd)
  have pC : PeriodicXY C d.Lx d.Ly :=
    (d.per_rho.mul (d.per_aw.map Real.sqrt)).mul (periodic_liftY _ _ _ d.per_eta)
  have sQ : ContDiff ℝ ∞ Q := contDiff_const.mul (d.sa.comp contDiff_fst)
  have pQ : PeriodicXY Q d.Lx d.Ly := (periodic_liftX _ _ _ d.per_a).map (2 * ·)
  have hQ (z : Plane) : Q z ≠ 0 := (mul_pos (by norm_num) (d.pa z.1)).ne'
  have sF : ContDiff ℝ ∞ F := (d.sp.mul d.smooth_w).mul (sh.comp contDiff_fst)
  have sG : ContDiff ℝ ∞ G := (d.sp.mul (sC.div sQ hQ)).mul (sh.comp contDiff_fst)
  have pF : PeriodicXY F d.Lx d.Ly := (d.per_p.mul d.per_w).mul (periodic_liftX _ _ _ ph)
  have pG : PeriodicXY G d.Lx d.Ly := (d.per_p.mul (pC.div pQ)).mul (periodic_liftX _ _ _ ph)
  let I := rectFunctional d.Lx d.Ly
  let u : C(Plane,ℝ) := ⟨φ,sφ.continuous⟩
  let ux : C(Plane,ℝ) := ⟨partialX φ,(smooth_partialX _ sφ).continuous⟩
  let uxx : C(Plane,ℝ) := ⟨partialX (partialX φ),(smooth_partialX _ (smooth_partialX _ sφ)).continuous⟩
  let uyx : C(Plane,ℝ) := ⟨partialY (partialX φ),(smooth_partialY _ (smooth_partialX _ sφ)).continuous⟩
  let f : C(Plane,ℝ) := ⟨F,sF.continuous⟩
  let fx : C(Plane,ℝ) := ⟨partialX F,(smooth_partialX _ sF).continuous⟩
  let fxx : C(Plane,ℝ) := ⟨partialX (partialX F),(smooth_partialX _ (smooth_partialX _ sF)).continuous⟩
  let g : C(Plane,ℝ) := ⟨G,sG.continuous⟩
  let gxy : C(Plane,ℝ) := ⟨partialX (partialY G),(smooth_partialX _ (smooth_partialY _ sG)).continuous⟩
  have hx : I (u*fx) = -I (ux*f) := smooth_rect_ibp_x d.Lx d.Ly d.hLx φ F sφ sF pφ pF
  have hxx : I (u*fxx) = I (uxx*f) := smooth_rect_ibp_xx d.Lx d.Ly d.hLx φ F sφ sF pφ pF
  have hxy : I (u*gxy) = I (uyx*g) := smooth_rect_ibp_xy d.Lx d.Ly d.hLx d.hLy φ G sφ sG pφ pG
  have hleft : rectIntegral d.Lx d.Ly (fun x y => φ (x,y) *
      ((partialX (partialX F) (x,y) + partialX F (x,y)) / 2 + partialX (partialY G) (x,y))) =
      I ((1/2 : ℝ) • (u*fxx+u*fx)+u*gxy) := by
    congr 1
    funext x y
    change _ = (1/2) * (φ (x,y) * partialX (partialX F) (x,y) + φ (x,y) * partialX F (x,y)) +
      φ (x,y) * partialX (partialY G) (x,y)
    ring
  have hright : (∫ x in Icc 0 d.Lx, h x * tangentLocalVarianceRiskDensity d φ x) =
      I ((1/2 : ℝ) • (uxx*f-ux*f)+uyx*g) := by
    simp only [tangentLocalVarianceRiskDensity,marginal,← integral_const_mul, I, rectFunctional]
    change (rectIntegral d.Lx d.Ly (fun x y => h x * (d.p (x,y) *
      (d.w (x,y) * ((partialX (partialX φ) (x,y) - partialX φ (x,y)) / 2) +
        C (x,y) / Q (x,y) * partialY (partialX φ) (x,y))))) = _
    congr 1
    funext x y
    change _ = (1/2) * (partialX (partialX φ) (x,y) * F (x,y) - partialX φ (x,y) * F (x,y)) +
      partialY (partialX φ) (x,y) * G (x,y)
    dsimp only [F,G,C,Q]
    ring
  rw [hleft,hright]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hx,hxx,hxy]
  ring

end DufetelleMath.MathematicalFinance
