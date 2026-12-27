/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TerminalSmileDensityLimit
import Mathlib.Tactic

/-! Uniform limits for terminal smile tangents and their finite-shock prices. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

/-- The normalized finite price difference has the same uniform limit
as the first variation when the quadratic Taylor budget divided by the
window width is negligible at the chosen shock amplitude. -/
theorem tendstoUniformly_terminal_smile_finite_shocks
    {ι E : Type*} (l : Filter ι)
    (h u C : ι → ℝ) (priceChange tangent : ι → E → ℝ) (limit : E → ℝ)
    (hWidth : ∀ᶠ i in l, 0 < h i) (hShock : ∀ᶠ i in l, u i ≠ 0)
    (hRem : ∀ᶠ i in l, ∀ x, |priceChange i x-u i*tangent i x| ≤ C i*(u i)^2)
    (hSmall : Tendsto (fun i => |u i| *C i/h i) l (𝓝 0))
    (hTangent : TendstoUniformly (fun i x => 2*tangent i x/h i) limit l) :
    TendstoUniformly (fun i x => 2*priceChange i x/(h i*u i)) limit l := by
  rw [Metric.tendstoUniformly_iff] at hTangent ⊢
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  have hSmall' : Tendsto (fun i => 2*(|u i| *C i/h i)) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hSmall
  have hδ : ∀ᶠ i in l, 2*(|u i| *C i/h i) < ε/2 :=
    hSmall'.eventually (gt_mem_nhds hε')
  filter_upwards [hWidth,hShock,hRem,hδ,hTangent (ε/2) hε'] with i hi hu hR hδ hT
  intro x
  have hBound : dist (2*tangent i x/h i) (2*priceChange i x/(h i*u i)) ≤ 2*(|u i| *C i/h i) := by
    rw [dist_comm,Real.dist_eq,show
      2*priceChange i x/(h i*u i)-2*tangent i x/h i =
        2*(priceChange i x-u i*tangent i x)/(h i*u i) by field_simp [hi.ne',hu],
      abs_div,abs_mul,abs_mul,abs_of_pos hi,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    apply (div_le_iff₀ (mul_pos hi (abs_pos.mpr hu))).2
    calc
      _ ≤ 2*(C i*(u i)^2) := mul_le_mul_of_nonneg_left (hR x) (by norm_num)
      _ = _ := by
        rw [← sq_abs (u i)]
        field_simp [hi.ne']
  exact (dist_triangle _ (2*tangent i x/h i) _).trans_lt
    ((add_lt_add (hT x) (hBound.trans_lt hδ)).trans_eq (by ring))

/-- A uniform leading-order window estimate transfers the weighted
density limit to the complete normalized tangent smile. The bounded
coefficient can depend jointly on strike and on the profile. -/
theorem tendstoUniformly_terminalSmile_normalized_tangent
    {ι E D : Type*} (l : Filter ι) (strike : E → D) (weight : E → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ x, |weight x| ≤ B)
    (leading : ι → D → ℝ) (terminal : D → ℝ)
    (tangent : ι → E → ℝ) (width bias : ι → ℝ)
    (hLeading : TendstoUniformly leading terminal l) (hBias : Tendsto bias l (𝓝 0))
    (hEstimate : ∀ᶠ i in l, ∀ x, |2*tangent i x/width i-weight x*leading i (strike x)| ≤ bias i) :
    TendstoUniformly (fun i x => 2*tangent i x/width i)
      (fun x => weight x*terminal (strike x)) l := by
  rw [Metric.tendstoUniformly_iff] at hLeading ⊢
  intro ε hε
  let δ := ε/(2*(1+B))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hε' : 0 < ε/2 := by positivity
  filter_upwards [hLeading δ hδ,hBias.eventually (gt_mem_nhds hε'),hEstimate] with i hLead hb hE
  intro x
  have hLead' : |weight x*terminal (strike x)-weight x*leading i (strike x)| ≤ B*δ := by
    rw [← mul_sub,abs_mul]
    have h := hLead (strike x)
    rw [Real.dist_eq] at h
    exact mul_le_mul (hw x) h.le (abs_nonneg _) hB
  have hSmall : B*δ < ε/2 := by
    change B*(ε/(2*(1+B))) < ε/2
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (show 0 < 2*(1+B) by positivity)).2 (by nlinarith only [hε])
  rw [Real.dist_eq]
  refine (abs_sub_le _ (weight x*leading i (strike x)) _).trans_lt ?_
  have hR : |weight x*leading i (strike x)-2*tangent i x/width i| < ε/2 := by
    rw [abs_sub_comm]
    exact (hE x).trans_lt hb
  exact (add_lt_add (hLead'.trans_lt hSmall) hR).trans_eq (by ring)

/-- Uniform finite-shock convergence follows from the leading-order
density estimate and the scaled quadratic remainder. -/
theorem tendstoUniformly_terminalSmile_finite_shock_of_weighted_density_limit
    {ι E D : Type*} (l : Filter ι) (strike : E → D) (weight : E → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ x, |weight x| ≤ B)
    (leading : ι → D → ℝ) (terminal : D → ℝ)
    (tangent priceChange : ι → E → ℝ) (width amplitude C bias : ι → ℝ)
    (hLeading : TendstoUniformly leading terminal l) (hBias : Tendsto bias l (𝓝 0))
    (hEstimate : ∀ᶠ i in l, ∀ x, |2*tangent i x/width i-weight x*leading i (strike x)| ≤ bias i)
    (hWidth : ∀ᶠ i in l, 0 < width i) (hShock : ∀ᶠ i in l, amplitude i ≠ 0)
    (hRem : ∀ᶠ i in l, ∀ x, |priceChange i x-amplitude i*tangent i x| ≤ C i*(amplitude i)^2)
    (hSmall : Tendsto (fun i => |amplitude i| * C i/width i) l (𝓝 0)) :
    TendstoUniformly (fun i x => 2*priceChange i x/(width i*amplitude i))
      (fun x => weight x*terminal (strike x)) l :=
  tendstoUniformly_terminal_smile_finite_shocks l width amplitude C priceChange tangent
    (fun x => weight x*terminal (strike x)) hWidth hShock hRem hSmall
    (tendstoUniformly_terminalSmile_normalized_tangent l strike weight hB hw leading terminal tangent width bias
      hLeading hBias hEstimate)

/-- The limiting variance-weighted smile is uniform in strike and in
the profile whenever the leading window estimate is uniform. A finite
shock has the same limit under the scaled Taylor remainder condition. -/
theorem tendstoUniformly_terminalSmile_terminal_window_price
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p q T h₀ : ℝ} (hpq : p.HolderConjugate q) (hh₀ : 0 < h₀) (D : Set ℝ) [CompactSpace D]
    (param : ℝ → Ω → ℝ × {v : ℝ≥0 // 0 < v}) (terminal : Ω → ℝ × {v : ℝ≥0 // 0 < v})
    (hParam : ∀ h, Measurable (param h)) (hTerminal : Measurable terminal)
    (hLim : ∀ᵐ w ∂μ, Tendsto (fun h => param h w) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (terminal w)))
    (v₀ : Ω → ℝ) (hv₀ : ∀ w, 0 < v₀ w)
    (hv : ∀ h w, v₀ w ≤ ((param h w).2.val : ℝ)) (hvT : ∀ w, v₀ w ≤ ((terminal w).2.val : ℝ))
    (hDom : MemLp (fun w => (Real.sqrt (2*Real.pi*v₀ w))⁻¹) (ENNReal.ofReal q) μ)
    (V : ℝ → Ω → ℝ) (v : Ω → ℝ) (hm : Measurable (Function.uncurry V)) (hvm : Measurable v)
    (hJoint : Integrable (Function.uncurry V) ((volume.restrict (Ioc (T-h₀) T)).prod μ))
    (hSlices : ∀ t ∈ Icc (T-h₀) T, MemLp (fun w => V t w-v w) (ENNReal.ofReal p) μ)
    (hFacLim : Tendsto (fun t => lpNorm (fun w => V t w-v w) (ENNReal.ofReal p) μ) (𝓝[Iic T] T) (𝓝 0))
    (hFT : MemLp v (ENNReal.ofReal p) μ)
    (strike : E → D) (weight : E → ℝ) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ x, |weight x| ≤ B)
    (tangent priceChange : ℝ → E → ℝ) (amplitude C bias : ℝ → ℝ)
    (hBias : Tendsto bias (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0))
    (hEstimate : ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0, ∀ x,
      |2*tangent h x/h-weight x*(∫ w,((∫ t in (T-h)..T,V t w)/h)*
        gaussianPDFReal (param h w).1 (param h w).2.val (strike x).val ∂μ)| ≤ bias h)
    (hShock : ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0, amplitude h ≠ 0)
    (hRem : ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0, ∀ x, |priceChange h x-amplitude h*tangent h x| ≤ C h*(amplitude h)^2)
    (hSmall : Tendsto (fun h => |amplitude h| * C h/h) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0)) :
    let limit := fun x => weight x*(∫ w,v w*gaussianPDFReal (terminal w).1 (terminal w).2.val (strike x).val ∂μ)
    TendstoUniformly (fun h x => 2*tangent h x/h) limit (𝓝[Ioi (0 : ℝ)] 0) ∧
      TendstoUniformly (fun h x => 2*priceChange h x/(h*amplitude h)) limit (𝓝[Ioi (0 : ℝ)] 0) := by
  intro limit
  have hLead := tendstoUniformly_terminalSmile_variance_weighted_density μ hpq hh₀ D
    param terminal hParam hTerminal hLim v₀ hv₀ hv hvT hDom V v hm hvm hJoint hSlices hFacLim hFT
  have hT := tendstoUniformly_terminalSmile_normalized_tangent _ strike weight hB hw _ _ tangent id bias
    hLead hBias hEstimate
  exact ⟨hT,tendstoUniformly_terminal_smile_finite_shocks _ id amplitude C priceChange tangent limit
    self_mem_nhdsWithin hShock hRem hSmall hT⟩

end DufetelleMath.MathematicalFinance
