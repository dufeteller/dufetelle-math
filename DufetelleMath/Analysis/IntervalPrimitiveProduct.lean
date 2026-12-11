import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Ring

/-! Product and square identities for real primitives with integrable derivatives. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DufetelleMath.Analysis

/-- An interval integral plus a constant defines an absolutely continuous function
on the unordered interval between the endpoints. -/
theorem integrated_equation_absolutelyContinuous
    {m g : ℝ → ℝ} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (hm : ∀ t ∈ uIcc a b, m t = m a + ∫ s in a..t, g s) :
    AbsolutelyContinuousOnInterval m a b := by
  have hP : AbsolutelyContinuousOnInterval (fun t => m a + ∫ s in a..t, g s) a b :=
    (show ContDiff ℝ 1 (fun _ : ℝ => m a) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval.add
      (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  exact hP.congr (fun t ht => (hm t ht).symm)

/-- Product identity for two integrated equations on an oriented interval. -/
theorem integrated_product_identity
    {m n g h : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b)
    (hm : ∀ t ∈ uIcc a b, m t = m a + ∫ s in a..t, g s)
    (hn : ∀ t ∈ uIcc a b, n t = n a + ∫ s in a..t, h s) :
    m b * n b - m a * n a = ∫ t in a..b, g t * n t + m t * h t := by
  let M := fun t => m a + ∫ s in a..t, g s
  let N := fun t => n a + ∫ s in a..t, h s
  have hleft : a ∈ uIcc a b := left_mem_uIcc
  have hM : AbsolutelyContinuousOnInterval M a b :=
    (show ContDiff ℝ 1 (fun _ : ℝ => m a) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval.add
      (hg.absolutelyContinuousOnInterval_intervalIntegral hleft)
  have hN : AbsolutelyContinuousOnInterval N a b :=
    (show ContDiff ℝ 1 (fun _ : ℝ => n a) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval.add
      (hh.absolutelyContinuousOnInterval_intervalIntegral hleft)
  have hp := hM.integral_deriv_mul_eq_sub hN
  have he : (∫ t in a..b, deriv M t * N t + M t * deriv N t) =
      ∫ t in a..b, g t * n t + m t * h t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_hasDerivAt_integral, hh.ae_hasDerivAt_integral] with t hgt hht
    intro ht
    have hu := uIoc_subset_uIcc ht
    have hdM : HasDerivAt M (g t) t := (hgt hu a hleft).const_add (m a)
    have hdN : HasDerivAt N (h t) t := (hht hu a hleft).const_add (n a)
    rw [hdM.deriv, hdN.deriv]
    change g t * (n a + ∫ s in a..t, h s) + (m a + ∫ s in a..t, g s) * h t = _
    rw [← hm t hu, ← hn t hu]
  rw [he, show M b = m b from (hm b right_mem_uIcc).symm,
    show N b = n b from (hn b right_mem_uIcc).symm,
    show M a = m a by simp [M], show N a = n a by simp [N]] at hp
  exact hp.symm

/-- Square identity for an integrated equation on an oriented interval. -/
theorem integrated_square_identity
    {m g : ℝ → ℝ} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (hm : ∀ t ∈ uIcc a b, m t = m a + ∫ s in a..t, g s) :
    m b ^ 2 - m a ^ 2 = ∫ t in a..b, 2 * m t * g t := by
  convert integrated_product_identity hg hg hm hm using 1
  · ring
  · congr 1
    funext t
    ring

/-- Product rule expressed entirely using Lebesgue integrals over half-open intervals. -/
theorem setIntegral_primitive_product {g h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Ioc a b)) (hh : IntegrableOn h (Ioc a b)) :
    (∫ s in Ioc a b, g s) * (∫ s in Ioc a b, h s) =
      ∫ s in Ioc a b, (∫ r in Ioc a s, g r) * h s + (∫ r in Ioc a s, h r) * g s := by
  let m := fun s => ∫ r in a..s, g r
  let n := fun s => ∫ r in a..s, h r
  have hp := integrated_product_identity
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hg)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hh)
    (m := m) (n := n) (fun s _ => by simp [m]) (fun s _ => by simp [n])
  have hm : m a = 0 := by simp [m]
  have hn : n a = 0 := by simp [n]
  rw [hm, hn, zero_mul, sub_zero, intervalIntegral.integral_of_le hab] at hp
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  refine hp.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  dsimp [m, n]
  rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le]
  ring

end DufetelleMath.Analysis
