/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.SpatialGaussianJetStrongContinuity
import LSV.Interval.LinearGaussianFluxJets
import LSV.PlanarEulerGridTimes

/-! Adapted from LSV.Classical.WholeSpaceGaussianW21Continuity for a normalized linear curve. -/

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- All six actual jets of the same density, as one element of a finite
product of real L1 spaces. They are identified with actual derivatives below. -/
def timeGaussianDensityJetsL1 (ε : ℝ) (hε : 0<ε) (t : Icc (0:ℝ) T) :
    Fin 6→Lp ℝ 1 (volume : Measure (ℝ×ℝ)) :=
  fun i=>spatialGaussianLawJetL1 (C.law t) (ε*(1+t.1))
    (mul_pos hε (by linarith [t.2.1])) i

theorem timeGaussianDensityJetsL1_actual (ε : ℝ) (hε : 0<ε)
    (t : Icc (0:ℝ) T) (i : Fin 6) :
    (fun z=>(C.timeGaussianDensityJetsL1 ε hε t i) z)=ᵐ[volume]
      spatialTestJet (fun z=>C.timeGaussianDensity ε (t,z)) i := by
  rw [C.timeGaussianDensityJet_actual ε hε t t.2.1 i]
  exact (spatialGaussianLawJet_integrable (C.law t) (ε*(1+t.1))
    (mul_pos hε (by linarith [t.2.1])) i).coeFn_toL1

/-- Strong W2,1 continuity on the entire closed horizon, including time0.
Only narrow continuity of the original probability curve is used. -/
theorem timeGaussianDensityJetsL1_continuous (ε : ℝ) (hε : 0<ε) :
    Continuous (C.timeGaussianDensityJetsL1 ε hε) := by
  apply continuous_pi
  intro i
  exact spatialGaussianLawJetL1_continuous (fun t : Icc (0:ℝ) T=>C.law t)
    (C.continuous.comp continuous_subtype_val) (fun t=>ε*(1+t.1)) (by fun_prop)
    (fun t=>mul_pos hε (by linarith [t.2.1])) i

/-- A common genuine W2,1 norm bound for the smoothed density at all times. -/
theorem timeGaussianDensity_uniform_W21_bound (ε : ℝ) (hε : 0<ε) :
    ∃B : ℝ,0≤B ∧ ∀t∈Icc (0:ℝ) T,
      (∀i : Fin 6,Integrable (spatialTestJet (fun z=>C.timeGaussianDensity ε (t,z)) i) volume) ∧
      (∑i : Fin 6,∫z,|spatialTestJet (fun z=>C.timeGaussianDensity ε (t,z)) i z|)≤B := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianLawWeight_jet_uniform_L1 ε hε
  refine ⟨6*B,by positivity,?_⟩
  intro t ht
  have hA : ε≤ε*(1+t):=by nlinarith [ht.1]
  have hi (i : Fin 6) := hb (C.law t) (ε*(1+t)) hA (fun _=>1) measurable_const (integrable_const 1) i
  refine ⟨fun i=>(hi i).1,?_⟩
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hi i).2)
  simpa only [Real.norm_eq_abs,abs_one,integral_const,probReal_univ,smul_eq_mul,one_mul,mul_one,Nat.cast_ofNat,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    timeGaussianDensity,gaussianDensity,spatialGaussianLawDensity] using hh

/-- Uniform time continuity in the sum of the six actual spatial L1 jets.
The modulus is derived, including at time0, without a moment of the
original law and without any continuity of the original coefficients in time. -/
theorem timeGaussianDensity_uniform_W21_modulus (ε : ℝ) (hε : 0<ε) :
    ∀η : ℝ,0<η→∃δ : ℝ,0<δ ∧ ∀s∈Icc (0:ℝ) T,∀t∈Icc (0:ℝ) T,
      |s-t|<δ→(∑i : Fin 6,∫z,|spatialTestJet (fun y=>C.timeGaussianDensity ε (s,y)) i z-
        spatialTestJet (fun y=>C.timeGaussianDensity ε (t,y)) i z|)<η := by
  intro η hη
  obtain ⟨δ,hδ,hd⟩:=spatialGaussianLawJets_uniform_L1_modulus
    (fun t : Icc (0:ℝ) T=>C.law t) (C.continuous.comp continuous_subtype_val)
    (fun t=>ε*(1+t.1)) (by fun_prop) (fun t=>mul_pos hε (by linarith [t.2.1])) η hη
  refine ⟨δ,hδ,?_⟩
  intro s hs t ht hst
  simp_rw [C.timeGaussianDensityJet_actual ε hε s hs.1,C.timeGaussianDensityJet_actual ε hε t ht.1]
  exact hd ⟨s,hs⟩ ⟨t,ht⟩ (by simpa only [Subtype.dist_eq,Real.dist_eq] using hst)

/-- Spatial W2,1 freezing errors vanish uniformly on every Euler cell.
This is a density-jet statement; the cumulative adjoint kernel defect
requires a separate spatial expansion. -/
theorem timeGaussianDensity_euler_cell_uniform_W21 (ε : ℝ) (hε : 0<ε)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠn : ℕ in atTop,∀k : ℕ,k≤n→∀s : ℝ,
      s∈Icc ((k:ℝ)*planarEulerMesh T n) (((k:ℝ)+1)*planarEulerMesh T n)→
      (∑i : Fin 6,∫z,|spatialTestJet (fun y=>C.timeGaussianDensity ε (s,y)) i z-
        spatialTestJet (fun y=>C.timeGaussianDensity ε ((k:ℝ)*planarEulerMesh T n,y)) i z|)<η := by
  obtain ⟨δ,hδ,hd⟩:=C.timeGaussianDensity_uniform_W21_modulus ε hε η hη
  have hev:= (planarEulerMesh_tendsto_zero T).eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with n hn
  intro k hk s hs
  have hh:0<planarEulerMesh T n:=planarEulerMesh_pos T hT n
  have hleft : 0≤(k:ℝ)*planarEulerMesh T n:=mul_nonneg (Nat.cast_nonneg k) hh.le
  have hright : ((k:ℝ)+1)*planarEulerMesh T n≤T := by
    calc _≤((n:ℝ)+1)*planarEulerMesh T n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk 1) hh.le
      _=T:=by simpa only [Nat.cast_add,Nat.cast_one] using planarEulerMesh_covers T n
  apply hd s ⟨hleft.trans hs.1,hs.2.trans hright⟩
    ((k:ℝ)*planarEulerMesh T n) ⟨hleft,(by linarith [hh.le])⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
  have he : s-(k:ℝ)*planarEulerMesh T n≤planarEulerMesh T n:=by nlinarith [hs.2]
  exact he.trans_lt hn

end Interval.LinearCurve
end
end LSV
