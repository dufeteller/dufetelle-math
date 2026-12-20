import Foundations.Analysis.WeakScalarPriceJetLeibniz
import Foundations.MeasureTheory.BoundedRealLpMultiplier

/-! Square-norm estimates for products of scalar price jets. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.Analysis

open DufetelleMath.MeasureTheory

private theorem exists_bounded_scalar_mul_L2 {μ : Measure ℝ} {a b : ℝ → ℝ} {A B : ℝ}
    (ha : AEStronglyMeasurable a μ) (ha₀ : 0 ≤ A) (haB : ∀ᵐ z ∂μ, ‖a z‖ ≤ A)
    (hb : MemLp b 2 μ) (hbB : ‖hb.toLp b‖ ≤ B) :
    ∃ u : Lp ℝ 2 μ, u =ᵐ[μ] (fun z => a z*b z) ∧ ‖u‖ ≤ A*B := by
  let E : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := boundedRealLpMultiplier ha haB
  let u := E (hb.toLp b)
  have he : u =ᵐ[μ] (fun z => a z*b z) := by
    filter_upwards [boundedRealLpMultiplier_ae ha haB (hb.toLp b),hb.coeFn_toLp] with z h₀ h₁
    rw [show u z = a z*hb.toLp b z from h₀,h₁]
  exact ⟨u,he,(E.le_of_opNorm_le (norm_boundedRealLpMultiplier_le ha ha₀ haB) _).trans
    (mul_le_mul_of_nonneg_left hbB ha₀)⟩

/-- Lower scalar jets use the supremum norm. The highest jet can use only
its square norm because each Leibniz term has at most one top derivative. -/
theorem exists_scalarPriceJetProduct_L2_bound (u v : ℕ → ℝ → ℝ) (μ : Measure ℝ) {s k : ℕ}
    (hs : 0 < s) (hk : k ≤ s) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ i ≤ s, MemLp (u i) 2 μ) (hv : ∀ i ≤ s, MemLp (v i) 2 μ)
    (hu₂ : ∀ i (hi : i ≤ s), ‖(hu i hi).toLp (u i)‖ ≤ A)
    (hv₂ : ∀ i (hi : i ≤ s), ‖(hv i hi).toLp (v i)‖ ≤ B)
    (huInf : ∀ i < s, ∀ᵐ x ∂μ, ‖u i x‖ ≤ A) (hvInf : ∀ i < s, ∀ᵐ x ∂μ, ‖v i x‖ ≤ B) :
    ∃ w : Lp ℝ 2 μ, w =ᵐ[μ] scalarPriceJetProduct u v k ∧ ‖w‖ ≤ (2 : ℝ)^k*A*B := by
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      ∃ w : Lp ℝ 2 μ, w =ᵐ[μ] (fun x => u i x*v (k-i) x) ∧ ‖w‖ ≤ A*B := by
    have hi₀ : i ≤ s := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk
    have hi₁ : k-i ≤ s := (Nat.sub_le _ _).trans hk
    by_cases h : i < s
    · exact exists_bounded_scalar_mul_L2 (hu i hi₀).aestronglyMeasurable hA (huInf i h) (hv (k-i) hi₁) (hv₂ (k-i) hi₁)
    · have h' : k-i < s := by omega
      obtain ⟨w,he,hn⟩ := exists_bounded_scalar_mul_L2 (hv (k-i) hi₁).aestronglyMeasurable hB (hvInf (k-i) h')
        (hu i hi₀) (hu₂ i hi₀)
      exact ⟨w,he.mono (fun _ hx => hx.trans (mul_comm _ _)),hn.trans_eq (mul_comm _ _)⟩
  choose a ha hnorm using hTerm
  let w (i : ℕ) : Lp ℝ 2 μ := if hi : i ∈ Finset.range (k+1) then (k.choose i : ℝ) • a i hi else 0
  let W := ∑ i ∈ Finset.range (k+1), w i
  have hw (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      w i =ᵐ[μ] (fun x => (k.choose i : ℝ)*(u i x*v (k-i) x)) := by
    have he : w i = (k.choose i : ℝ) • a i hi := dite_eq_left hi
    rw [he]
    filter_upwards [Lp.coeFn_smul (k.choose i : ℝ) (a i hi),ha i hi] with x hs hu
    rw [hs,Pi.smul_apply,smul_eq_mul,hu]
  have hNorm (i : ℕ) (hi : i ∈ Finset.range (k+1)) : ‖w i‖ ≤ (k.choose i : ℝ)*(A*B) := by
    have he : w i = (k.choose i : ℝ) • a i hi := dite_eq_left hi
    rw [he,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (k.choose i : ℝ))]
    exact mul_le_mul_of_nonneg_left (hnorm i hi) (by positivity)
  have he : W =ᵐ[μ] scalarPriceJetProduct u v k := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (k+1)) w,(eventually_all_finset _).mpr hw] with x h₀ h₁
    exact h₀.trans (Finset.sum_congr rfl fun i hi => h₁ i hi)
  refine ⟨W,he,(norm_sum_le _ _).trans ((Finset.sum_le_sum hNorm).trans_eq ?_)⟩
  rw [← Finset.sum_mul]
  have hc : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = (2 : ℝ)^k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [hc,mul_assoc]

end DufetelleMath.Analysis
