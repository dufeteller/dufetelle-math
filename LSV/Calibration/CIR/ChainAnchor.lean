/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainLog

/-!
# A weighted increment bound from an anchored product on price sections
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}


variable {E w : ℝ → ℝ}

theorem anchor_cost (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hi : Integrable E) (hp : ∀ x, 0 ≤ E x)
    (hd : ∀ᵐ y ∂volume.restrict (box (K+2)), deriv f y ^ 2 ≤ E y)
    (hx : x ∈ box K) (hδ : δ ∈ Ioc (0:ℝ) 1) (hz : |y-x| ≤ 2*δ) :
    (f y-f x)^2 ≤ 2*δ*near E δ x := by
  have ha := abs_le.mp hz
  have hx' : x ∈ Icc (x-2*δ) (x+2*δ) := ⟨by linarith [hδ.1],by linarith [hδ.1]⟩
  have hy : y ∈ Icc (x-2*δ) (x+2*δ) := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hs : Icc (x-2*δ) (x+2*δ) ⊆ box (K+2) :=
    Icc_subset_Icc (by linarith [hx.1,hδ.2]) (by linarith [hx.2,hδ.2])
  have he : near E δ x = ∫ u in Icc (x-2*δ) (x+2*δ), E u := by
    rw [near,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      have h : |z-x| ≤ 2*δ ↔ z ∈ Icc (x-2*δ) (x+2*δ) := by
        rw [abs_le,mem_Icc]
        constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
      simp only [indicator,h]
      split <;> simp_all only
  have aux {a b : ℝ} (hab : a ≤ b) (hs' : Icc a b ⊆ Icc (x-2*δ) (x+2*δ))
      (hl : b-a ≤ 2*δ) : (f b-f a)^2 ≤ 2*δ*near E δ x := by
    have hh := (integral_product_bound (μ := volume.restrict (Icc a b))
      (integrable_const 1) hi.integrableOn (measurable_deriv f).aestronglyMeasurable
      (by
        filter_upwards [ae_mono (Measure.restrict_mono (hs'.trans hs) le_rfl) hd] with z hz
        exact ⟨zero_le_one,hp z,by simpa only [one_mul] using hz⟩)).2
    rw [← (hf a b).integral_deriv_eq_sub,intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc,he]
    rw [integral_const,Measure.real,Measure.restrict_apply_univ,← Measure.real,
      volume_real_Icc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul hl (setIntegral_mono_set hi.integrableOn
      (ae_of_all _ hp) (Eventually.of_forall fun _ h => hs' h)) (integral_nonneg hp) (by linarith [hδ.1]))
  rcases le_total x y with h|h
  · exact aux h (Icc_subset_Icc hx'.1 hy.2) ha.2
  rw [sub_sq_comm]
  exact aux h (Icc_subset_Icc hy.1 hx'.2) (by linarith [ha.1])

theorem anchor_energy (hw : ∀ a b, AbsolutelyContinuousOnInterval w a b)
    (hh : ∀ a b, AbsolutelyContinuousOnInterval h a b)
    (hc : Continuous w) (hs : ∀ x, w x ^ 2 ∈ Ioc (0:ℝ) 1)
    (hp : ∀ x, 0 ≤ E x) (hi : Integrable E)
    (hd : ∀ y, ∀ᵐ x ∂volume.restrict (box (K+2)),
      deriv (fun u => w u*(h u-h y)) x ^ 2 ≤ E x) :
    Energy K h (fun x => w x ^ 2) E := by
  refine ⟨(hc.pow 2).continuousOn,fun x _ => hs x,hp,hi,?_⟩
  intro x hx δ hδ y hy
  have ha : ∀ a b, AbsolutelyContinuousOnInterval (fun u => w u*(h u-h y)) a b :=
    fun a b => (hw a b).mul ((hh a b).sub
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval)
  have he := anchor_cost ha hi hp (hd y) hx hδ hy
  rw [sq_abs,sub_sq_comm (h y),← mul_pow]
  simpa only [sub_self,mul_zero,zero_sub,neg_sq] using he


end Chain

end
end LSV.Calibration.CIR
