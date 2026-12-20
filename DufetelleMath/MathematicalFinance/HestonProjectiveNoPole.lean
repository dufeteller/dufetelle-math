import Foundations.Analysis.ProjectivePathNoPole
import Foundations.Analysis.ProjectivePathOnCompact
import DufetelleMath.MathematicalFinance.HestonAffineCharacteristic

/-! Projective continuation of the affine Heston Riccati coefficient. -/

open Complex Filter Set

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The projective quotient of a real-time linear Heston pair satisfies
the published Riccati field wherever the denominator is nonzero. -/
theorem hasDerivAt_hestonProjectiveRiccati {n d : ℝ → ℂ} {κ ξ ρ a u t : ℝ} (hd₀ : d t ≠ 0) :
    let p : ℂ := ξ^2/2
    let q : ℂ := (ρ:ℂ)*ξ*a*(I*u)-κ
    let r : ℂ := (a:ℂ)^2*((I*u)^2-I*u)/2
    HasDerivAt n ((q/2)*n t+r*d t) t → HasDerivAt d (-p*n t-(q/2)*d t) t →
    HasDerivAt (fun x => n x/d x) (hestonCharacteristicRiccati κ ξ ρ a u (n t/d t)) t := by
  intro p q r hn hd
  convert hn.div hd hd₀ using 1
  unfold hestonCharacteristicRiccati p q r
  field_simp [hd₀]
  ring

/-- The dissipative finite-time Riccati estimate rules out a first zero
of the denominator of a nonzero global Heston linear pair. -/
theorem hestonProjective_denominator_ne_zero {n d : ℝ → ℂ} {κ ξ ρ a u T : ℝ}
    (hnc : Continuous n) (hdc : Continuous d) (hd₀ : d 0 ≠ 0) (hκ : 0 ≤ κ) (hρ : |ρ| ≤ 1)
    (hInit : (n 0/d 0).re ≤ 0) (hPair : ∀ t ∈ Icc 0 T, n t ≠ 0 ∨ d t ≠ 0) :
    let p : ℂ := ξ^2/2
    let q : ℂ := (ρ:ℂ)*ξ*a*(I*u)-κ
    let r : ℂ := (a:ℂ)^2*((I*u)^2-I*u)/2
    (∀ t ∈ Icc 0 T, HasDerivAt n ((q/2)*n t+r*d t) t) →
    (∀ t ∈ Icc 0 T, HasDerivAt d (-p*n t-(q/2)*d t) t) →
    ∀ t ∈ Icc 0 T, d t ≠ 0 := by
  intro p q r hn hd
  let F := hestonCharacteristicRiccati κ ξ ρ a u
  let B := Real.exp T*Complex.normSq (n 0/d 0)+(Real.exp T-1)*Complex.normSq (F 0)
  apply projectivePath_denominator_ne_zero hnc hdc hd₀ hPair (M := Real.sqrt B)
  intro t ht hNoZero
  obtain ⟨z,hzc,hNear⟩ := exists_continuous_projectivePath_near_Icc ht.1 hnc hdc hNoZero
  have hVal (v : ℝ) (hv : v ∈ Icc 0 t) : z v = n v/d v := (hNear v hv).eq_of_nhds
  have hDer (v : ℝ) (hv : v ∈ Icc 0 t) : HasDerivAt z (F (z v)) v := by
    have hvT : v ∈ Icc 0 T := ⟨hv.1,hv.2.trans ht.2⟩
    have hp := hasDerivAt_hestonProjectiveRiccati (κ := κ) (ξ := ξ) (ρ := ρ) (a := a) (u := u)
      (hNoZero v hv) (hn v hvT) (hd v hvT)
    exact (hVal v hv).symm ▸ (hp.congr_of_eventuallyEq (hNear v hv))
  have hz0 : z 0 = n 0/d 0 := hVal 0 ⟨le_rfl,ht.1⟩
  have hRe0 : (z 0).re ≤ 0 := (congrArg Complex.re hz0).trans_le hInit
  have hE := hestonCharacteristicRiccati_normSq_le hzc hκ hρ hRe0 hDer t ⟨ht.1,le_rfl⟩
  have hExp : Real.exp t ≤ Real.exp T := Real.exp_monotone ht.2
  have hSq : Complex.normSq (z t) ≤ B := hE.trans (by
    rw [hz0]
    exact add_le_add (mul_le_mul_of_nonneg_right hExp (Complex.normSq_nonneg _))
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hExp 1) (Complex.normSq_nonneg _)))
  have hNorm : ‖z t‖ ≤ Real.sqrt B := by rw [Complex.norm_def]; exact Real.sqrt_le_sqrt hSq
  rw [hVal t ⟨ht.1,le_rfl⟩,norm_div] at hNorm
  exact (div_le_iff₀ (norm_pos_iff.mpr (hNoZero t ⟨ht.1,le_rfl⟩))).mp hNorm

end DufetelleMath.MathematicalFinance
