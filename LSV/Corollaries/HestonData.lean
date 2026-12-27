/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.PositiveData

/-!
# Time-dependent Heston parameters and the uniform boundary limit
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

/-- Only the volatility of volatility needs a uniform positive lower bound.
Time coefficients are Borel. No extrema are assumed to be attained. -/
structure HestonData where
  T : ℝ
  Tpos : 0 < T
  a : ℝ × ℝ → ℝ
  κ : ℝ → ℝ
  θ : ℝ → ℝ
  ξ : ℝ → ℝ
  ρ : ℝ → ℝ
  ma : Measurable a
  mκ : Measurable κ
  mt : Measurable θ
  mx : Measurable ξ
  mr : Measurable ρ
  K : ℝ
  c : ℝ
  Kpos : 0 < K
  cpos : 0 < c
  rhoStar : ℝ
  rho_lt : rhoStar < 1
  kappa : ∀ t ∈ Icc 0 T, 0 < κ t ∧ κ t ≤ K
  theta : ∀ t ∈ Icc 0 T, 0 < θ t ∧ θ t ≤ K
  xi : ∀ t ∈ Icc 0 T, c ≤ ξ t ∧ ξ t ≤ K
  rho : ∀ t ∈ Icc 0 T, |ρ t| ≤ rhoStar

namespace HestonData
variable (H : HestonData)

def ratio (t : ℝ) := 2*H.κ t * H.θ t / (H.ξ t)^2
def index := sInf (H.ratio '' Icc 0 H.T)
def s (w : Point) := H.ξ w.1

theorem xpos {t : ℝ} (ht : t ∈ Icc 0 H.T) : 0 < H.ξ t :=
  H.cpos.trans_le (H.xi t ht).1

def model : Model where
  T := H.T
  T_pos := H.Tpos
  I := Ioi 0
  isOpen := isOpen_Ioi
  interval := ordConnected_Ioi
  anchor := 1
  anchor_mem := (one_pos : (0:ℝ) < 1)
  a := H.a
  b := fun w => H.κ w.1 * (H.θ w.1 - w.2.2)
  eta := fun w => H.ξ w.1 * √w.2.2
  V := fun w => w.2.2
  rho := fun w => H.ρ w.1
  ma := H.ma
  mb := (H.mκ.comp measurable_fst).mul
    ((H.mt.comp measurable_fst).sub (measurable_snd.comp measurable_snd))
  meta' := (H.mx.comp measurable_fst).mul (measurable_snd.comp measurable_snd).sqrt
  mV := measurable_snd.comp measurable_snd
  mrho := H.mr.comp measurable_fst
  eta_pos := fun _ ht _ _ hy => mul_pos (H.xpos ht) (sqrt_pos.mpr hy)
  V_pos := fun _ _ _ _ hy => hy
  normalized := ⟨1,one_pos,fun _ _ _ => ⟨le_rfl,by simp⟩⟩
  rhoStar := H.rhoStar
  rho_lt := H.rho_lt
  correlation := fun _ ht _ _ _ => H.rho _ ht

theorem index_le {t : ℝ} (ht : t ∈ Icc 0 H.T) :
    H.index * (H.ξ t)^2 ≤ 2*H.κ t * H.θ t := by
  have hb : BddBelow (H.ratio '' Icc 0 H.T) := by
    refine ⟨0,?_⟩
    rintro z ⟨v,hv,rfl⟩
    have := (H.kappa v hv).1
    have := (H.theta v hv).1
    unfold ratio
    positivity
  exact (le_div_iff₀ (pow_pos (H.xpos ht) 2)).mp (csInf_le hb (mem_image_of_mem _ ht))

theorem localFeller : LocalFeller H.model H.s H.index := by
  intro r hr
  have hc := H.cpos
  have hk := H.Kpos
  refine ⟨(H.index-r)*H.c^2/(2*H.K),by have := sub_pos.mpr hr; positivity,?_⟩
  intro w hw hy
  have ht : w.1 ∈ Icc 0 H.T := hw.1
  have h₁ := (lt_div_iff₀ (by positivity : 0 < 2*H.K)).mp hy
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hc.le (H.xi w.1 ht).1 2) (sub_nonneg.mpr hr.le)
  have h₃ := mul_le_mul_of_nonneg_right (H.kappa w.1 ht).2 (show 0 ≤ w.2.2 from
    le_of_lt (show 0 < w.2.2 from hw.2))
  change r * (H.ξ w.1)^2 ≤ 2 * (H.κ w.1 * (H.θ w.1 - w.2.2))
  linarith only [h₁,h₂,h₃,H.index_le ht]

theorem log_section : SectionDerivative (Ioi 0) log (fun y => y⁻¹) := by
  refine ⟨_,EventuallyEq.rfl,fun a ha b hb => ?_,?_⟩
  · have hs : ContDiffOn ℝ 1 log (uIcc a b) := fun y hy =>
      (Real.contDiffAt_log.mpr (ne_of_gt (show 0 < y from
        ordConnected_Ioi.uIcc_subset ha hb hy))).contDiffWithinAt
    exact hs.absolutelyContinuousOnInterval
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact Real.hasDerivAt_log (ne_of_gt hy)

def sections : Sections H.model H.s where
  l := fun _ => 0
  sy := fun _ => 0
  ry := fun _ => 0
  ly := fun w => w.2.2⁻¹
  ml := measurable_const
  ms := measurable_const
  mr := measurable_const
  my := by fun_prop
  price := ae_of_all _ fun _ => ae_of_all _ fun y => sec_const univ (log y)
  factor := ae_of_all _ fun t => ae_of_all _ fun _ =>
    ⟨sec_const _ (H.ξ t),Or.inl ⟨sec_const _ (H.ρ t),log_section⟩⟩

end HestonData

end
end LSV.Interval.Corollaries
