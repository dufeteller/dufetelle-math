/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScalarHypotheses
import LSV.Interval.FieldBounds
import Foundations.Analysis.PlanarWeakTests

/-!
# The concrete generator columns for smooth compact tests

Only local boundedness in the interior is required for the factor
coefficients. The bound follows from (L) and (C), uniformly in time and
price. Derivatives below are actual directional Fréchet derivatives.
-/

open MeasureTheory Set Real
open scoped BoundedContinuousFunction ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

theorem Potential.local_R (P : Potential d) {K : Set ℝ}
    (hk : IsCompact K) (hi : K ⊆ d.I) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 d.T, ∀ y ∈ K, P.R (t,y) ≤ C := by
  obtain ⟨A,hA,h⟩ := P.envelope 1 zero_lt_one
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn
    ((P.continuous P.U (by simp)).mono (fun _ hw => ⟨hw.1,hi hw.2⟩))
  refine ⟨A * exp M,mul_pos hA (exp_pos _),?_⟩
  intro t ht y hy
  have he := h t ht y (hi hy)
  have hlo : P.U (t,y) ≤ M := (le_abs_self _).trans (hM (t,y) ⟨ht,hy⟩)
  rw [one_mul] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hlo) hA.le)
  linarith [abs_nonneg (P.Ut (t,y)),abs_nonneg (P.Uy (t,y)),abs_nonneg (P.Uyy (t,y))]

/-- Joint coefficient bounds on the projection of a test support. -/
theorem Bounds.local_coefficients (B : Bounds P D) (A : Target d)
    {K : Set ℝ} (hk : IsCompact K) (hi : K ⊆ d.I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ d.domain, w.2.2 ∈ K →
      ‖d.b w‖ ≤ C ∧ ‖d.eta w^2 / 2‖ ≤ C ∧
      ‖d.a (w.1,w.2.1) / 2‖ ≤ C ∧
      ‖d.rho w * d.eta w * sqrt (d.a (w.1,w.2.1))‖ ≤ C := by
  obtain ⟨M,hM,h⟩ := P.local_R hk hi
  let R := 1 + B.C * (M+M)
  have hC := B.positive
  have hR : 0 < R := by unfold R; positivity
  have hA := A.amin_pos.trans_le A.ordered
  refine ⟨R + A.amax + (1+R) * sqrt A.amax,by positivity,?_⟩
  intro w hw hy
  let z := |d.b w| + d.eta w^2
  have hZ : z ≤ R := by
    rcases le_total z 1 with hz | hz
    · exact hz.trans (le_add_of_nonneg_right (by positivity))
    have hg : z^B.h ≤ B.C * (P.R (w.1,w.2.2) + P.R (w.1,w.2.2)) :=
      B.growth _ hw.1 _ _ hw.2 _ hw.2
    have hh := h _ hw.1 _ hy
    exact (self_le_rpow_of_one_le hz B.one_lt.le).trans (hg.trans
      ((mul_le_mul_of_nonneg_left (add_le_add hh hh) hC.le).trans
        (le_add_of_nonneg_left zero_le_one)))
  have hb : |d.b w| ≤ R := (le_add_of_nonneg_right (sq_nonneg _)).trans hZ
  have he : d.eta w^2 ≤ R := (le_add_of_nonneg_left (abs_nonneg _)).trans hZ
  have he' : |d.eta w| ≤ 1 + R := by nlinarith [sq_abs (d.eta w)]
  have ha := A.abs_le _ hw.1 w.2.1
  have hρ : |d.rho w| ≤ 1 := (d.correlation _ hw.1 _ _ hw.2).trans d.rho_lt.le
  have hmix : |d.rho w| * |d.eta w| ≤ 1 + R := by
    simpa using mul_le_mul hρ he' (abs_nonneg _) zero_le_one
  have hp := mul_nonneg (by positivity : 0 ≤ 1 + R) (sqrt_nonneg A.amax)
  simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (d.eta w)),abs_mul,
    abs_of_nonneg (sqrt_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨by linarith, by linarith,by linarith,?_⟩
  exact (mul_le_mul hmix (sqrt_le_sqrt ((le_abs_self _).trans ha))
    (sqrt_nonneg _) (by positivity)).trans (le_add_of_nonneg_left (by positivity))

structure InteriorTest (d : Model) where
  φ : smoothCompactTests
  inside : ∀ z ∈ tsupport (φ : ℝ × ℝ → ℝ), z.2 ∈ d.I

namespace InteriorTest
variable (f : InteriorTest d)

def diff (v : ℝ × ℝ) : InteriorTest d where
  φ := ⟨smoothTestDerivative v f.φ,
    (f.φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    f.φ.property.2.fderiv_apply ℝ v⟩
  inside := fun z hz => f.inside z (tsupport_fderiv_apply_subset ℝ v hz)

def dx := f.diff (1,0)
def dy := f.diff (0,1)

def bounded : (ℝ × ℝ) →ᵇ ℝ := by
  let b := f.φ.property.2.exists_bound_of_continuous f.φ.property.1.continuous
  refine BoundedContinuousFunction.mkOfBound ⟨f.φ,f.φ.property.1.continuous⟩
    (b.choose+b.choose) fun x y => ?_
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (b.choose_spec x) (b.choose_spec y))

theorem bounded_apply (z : ℝ × ℝ) : f.bounded z = f.φ z := rfl

def Local (c : Point → ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ d.I →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ d.domain, w.2.2 ∈ K → ‖c w‖ ≤ C

def times (c : Point → ℝ) (hm : Measurable c) (hl : Local (d := d) c) : Observable d := by
  let K := Prod.snd '' tsupport (f.φ : ℝ × ℝ → ℝ)
  have hk : IsCompact K := IsCompact.image f.φ.property.2 continuous_snd
  have hi : K ⊆ d.I := image_subset_iff.mpr f.inside
  let h := hl K hk hi
  refine ⟨fun w => c w * f.bounded w.2,hm.mul (f.bounded.continuous.measurable.comp measurable_snd),
    h.choose * ‖f.bounded‖,mul_nonneg h.choose_spec.1 (norm_nonneg _),?_⟩
  intro w hw
  by_cases he : f.bounded w.2 = 0
  · rw [he,mul_zero,norm_zero]
    exact mul_nonneg h.choose_spec.1 (norm_nonneg _)
  have hy : w.2.2 ∈ K := ⟨w.2,subset_tsupport _ he,rfl⟩
  rw [norm_mul]
  exact mul_le_mul (h.choose_spec.2 w hw hy) (f.bounded.norm_coe_le_norm _)
    (norm_nonneg _) h.choose_spec.1

end InteriorTest

def Observable.add (u v : Observable d) : Observable d :=
  ⟨fun w => u.k w + v.k w,u.measurable.add v.measurable,u.bound+v.bound,
    add_nonneg u.nonneg v.nonneg,fun w hw => (norm_add_le _ _).trans
      (add_le_add (u.le w hw) (v.le w hw))⟩

namespace InteriorTest
variable (f : InteriorTest d)

/-- Decompose the generator of one test against the three conditional
densities. The returned functions are measurable and bounded on the domain. -/
def columns (f : InteriorTest d) (B : Bounds P D) (A : Target d) : FluxKind → Observable d := by
  have h₀ (K : Set ℝ) (hk : IsCompact K) (hi : K ⊆ d.I) := B.local_coefficients A hk hi
  have ma : Measurable (fun z : Point => d.a (z.1,z.2.1)) :=
    d.ma.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hb : Local (d := d) d.b := by
    intro K hk hi
    obtain ⟨C,hC,h⟩ := h₀ K hk hi
    exact ⟨C,hC,fun w hw hy => (h w hw hy).1⟩
  have he : Local (d := d) (fun z => d.eta z^2/2) := by
    intro K hk hi
    obtain ⟨C,hC,h⟩ := h₀ K hk hi
    exact ⟨C,hC,fun w hw hy => (h w hw hy).2.1⟩
  have ha : Local (d := d) (fun z => d.a (z.1,z.2.1)/2) := by
    intro K hk hi
    obtain ⟨C,hC,h⟩ := h₀ K hk hi
    exact ⟨C,hC,fun w hw hy => (h w hw hy).2.2.1⟩
  have hn : Local (d := d) (fun z => -(d.a (z.1,z.2.1)/2)) := by
    intro K hk hi
    obtain ⟨C,hC,h⟩ := ha K hk hi
    exact ⟨C,hC,fun w hw hy => by rw [norm_neg]; exact h w hw hy⟩
  have hm : Local (d := d) (fun z => d.rho z * d.eta z * sqrt (d.a (z.1,z.2.1))) := by
    intro K hk hi
    obtain ⟨C,hC,h⟩ := h₀ K hk hi
    exact ⟨C,hC,fun w hw hy => (h w hw hy).2.2.2⟩
  exact fun j => match j with
    | .physical => (f.dy.times _ d.mb hb).add
        (f.dy.dy.times _ ((d.meta'.pow_const 2).div_const _) he)
    | .calibrated => (f.dx.dx.times _ (ma.div_const _) ha).add
        (f.dx.times _ (ma.div_const _).neg hn)
    | .mixed => f.dx.dy.times _ ((d.mrho.mul d.meta').mul
        (continuous_sqrt.measurable.comp ma)) hm

end InteriorTest
end
end LSV.Interval
