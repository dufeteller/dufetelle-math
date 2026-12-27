/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualSpatial
import LSV.Calibration.CIR.DualPeriod

/-!
# Uniform Lq control of the adjoint solution and its price derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}


theorem price_mono (hf : IntegrableOn f domain) (hg : IntegrableOn g domain)
    (h : ∀ t ∈ dates, (∫ x in half, f (t,x)) ≤ ∫ x in half, g (t,x)) :
    (∫ z in domain, f z) ≤ ∫ z in domain, g z := by
  change IntegrableOn f domain (volume.prod volume) at hf
  change IntegrableOn g domain (volume.prod volume) at hg
  rw [domain,IntegrableOn,← Measure.prod_restrict] at hf hg
  change (∫ z in domain, f z ∂(volume.prod volume)) ≤ ∫ z in domain, g z ∂(volume.prod volume)
  rw [domain,← Measure.prod_restrict,integral_prod f hf,integral_prod g hg]
  exact integral_mono_ae hf.integral_prod_left hg.integral_prod_left
    ((ae_restrict_mem measurableSet_Icc).mono h)

theorem time_eq (hf : IntegrableOn f domain) (hg : IntegrableOn g domain)
    (h : ∀ x ∈ half, (∫ t in dates, f (t,x)) = ∫ t in dates, g (t,x)) :
    (∫ z in domain, f z) = ∫ z in domain, g z := by
  change IntegrableOn f domain (volume.prod volume) at hf
  change IntegrableOn g domain (volume.prod volume) at hg
  rw [domain,IntegrableOn,← Measure.prod_restrict] at hf hg
  change (∫ z in domain, f z ∂(volume.prod volume)) = ∫ z in domain, g z ∂(volume.prod volume)
  rw [domain,← Measure.prod_restrict,integral_prod_symm f hf,integral_prod_symm g hg]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono h)

theorem date_in {t : ℝ} (ht : t ∈ dates) : t ∈ time 1 := ⟨by linarith [ht.1],ht.2⟩

theorem Profile.cost (h : Profile a U F) (hp : 2 < p)
    (hm : 0 < m) (ha : ∀ t ∈ time 1, m ≤ a t) :
    moment domain U.u p ≤ 2*constant p m*moment domain F p := by
  have hi := on_compact (power_bdd U.bu (by linarith : 0 ≤ p)) domain_compact
  have hj := on_compact (power_bdd h.bounded (by linarith : 0 ≤ p)) domain_compact
  have hh := time_eq hi (reaction_int U hp) (fun x _ => h.power_time hp x)
  have he := price_mono (reaction_int U hp)
    ((hi.div_const 2).fun_add (hj.const_mul (constant p m)))
    (fun t ht => h.power_space hp hm (date_in ht) (ha _ (date_in ht)))
  rw [integral_add (hi.div_const _) (hj.const_mul _),integral_div,integral_const_mul] at he
  unfold moment
  linarith

theorem domain_sub : domain ⊆ core := by
  apply Set.prod_mono
  · norm_num [dates,time]
  exact Icc_subset_Icc_left (by norm_num)

theorem bounded_profile (hm : 0 < m) (M : ℝ) (hp : 2 < p) :
    ∃ C > (0:ℝ), ∀ {a : Line}, Bdd (frozen a) → (∀ t ∈ time 1, a t ∈ Icc m M) →
      ∀ {U : Flow} {F : Field}, Profile a U F →
      moment domain U.g p + moment domain U.u p ≤ C*moment domain F p := by
  obtain ⟨C,hC,h⟩ := interior_ge_two hm M 0 le_rfl hp.le
  have h₀ := charge_pos hp hm
  have hk : 0 < constant p m := by unfold constant; positivity
  refine ⟨C*(8*(2*constant p m)+8) + 2*constant p m,by positivity,?_⟩
  intro a hb ha U F H
  have he : Regular m M 0 U (frozen a) :=
    ⟨hm,le_rfl,hb,fun z hz => ha _ hz.1,fun t _ x _ y _ => by simp [frozen]⟩
  have hj := h (D := fun _ => 0) he H.bounded (by
    intro z hz
    simp [frozen,H.flux z.1 hz.1])
  have ht : 0 < p := by linarith
  rw [full_norm U.bu H.pu (fun t x => by rw [H.symm,abs_neg]) H.start ht,
    full_norm H.bounded H.pf (fun t x => by rw [H.source]) H.force ht] at hj
  have hi : moment domain U.g p ≤ moment core U.g p :=
    setIntegral_mono_set (on_compact (power_bdd U.bg ht.le) (cylinder_compact _))
      (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ => @domain_sub _)
  have hc := H.cost hp hm (fun t hu => (ha t hu).1)
  linarith only [hi,hj,hc,mul_le_mul_of_nonneg_left hc hC.le]

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
