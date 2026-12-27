/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition157Energy
import LSV.StrongExistence.EnergyHilbertTrace
import LSV.ContinuousWeakTimeEquation
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Reconstruction of the zero-trace energy by spatial Fourier testing.
The proof sums mode identities after cancelling the derivative frequency,
so the dominating time integral only uses the two L² gradients and fluxes. -/

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 500000
noncomputable section
namespace LSV.CommonMarginal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]


private def mode (b : HilbertBasis ι ℂ H) (i : ι) (f : H) := ⟪b i,f⟫_ℂ
private def pair (z w : ℂ) := (conj z * w).re

private theorem sum_pair (b : HilbertBasis ι ℂ H) (x y : H) :
    HasSum (fun i => pair (mode b i x) (mode b i y)) (⟪x,y⟫_ℂ).re := by
  simpa only [pair,mode,inner_conj_symm] using Complex.hasSum_re (b.hasSum_inner_mul_inner x y)

private theorem sum_sq (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖mode b i x‖^2) (‖x‖^2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) x]
  apply (sum_pair b x x).congr_fun
  intro i
  simp only [pair,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

private theorem mode_balance (z j k : ℂ) (l m : ℝ) :
    2 * ⟪z, ((l:ℂ)*Complex.I*j + (m:ℂ)*Complex.I*k)/2⟫_ℝ =
      -(pair ((l:ℂ)*Complex.I*z) j + pair ((m:ℂ)*Complex.I*z) k) := by
  simp [pair, real_inner_eq_re_inner ℂ, Complex.mul_re, Complex.mul_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

private theorem complex_primitive_energy_from_initial {d : ℝ → ℂ} {T t : ℝ} (z₀ : ℂ)
    (hd : IntervalIntegrable d volume 0 T) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    let U := fun s => z₀+∫ r in 0..s, d r
    ‖U t‖^2 = ‖z₀‖^2+(∫ s in 0..t, 2 * ⟪U s, d s⟫_ℝ) := by
  intro U
  have sub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hdt := hd.mono_set sub
  have hcoord (A : ℂ →L[ℝ] ℝ) : AbsolutelyContinuousOnInterval (fun s => A (U s)) 0 t := by
    have hI : IntervalIntegrable (fun s => A (d s)) volume 0 t :=
      ⟨A.integrable_comp hdt.1, A.integrable_comp hdt.2⟩
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => A z₀) 0 t :=
      (contDiff_const : ContDiff ℝ 1 _).contDiffOn.absolutelyContinuousOnInterval
    apply (hc.add (hI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)).congr
    intro s hs
    change A z₀+(∫ r in 0..s, A (d r))=A (z₀+∫ r in 0..s, d r)
    rw [map_add,A.intervalIntegral_comp_comm (hdt.mono_set (uIcc_subset_uIcc_left hs))]
  have hr := hcoord Complex.reCLM
  have hi := hcoord Complex.imCLM
  have hsq : AbsolutelyContinuousOnInterval (fun s => ‖U s‖^2) 0 t := by
    apply ((hr.fun_mul hr).add (hi.fun_mul hi)).congr
    intro s _
    change (U s).re*(U s).re+(U s).im*(U s).im=‖U s‖^2
    exact Complex.normSq_eq_norm_sq _
  have hFTC := hsq.integral_deriv_eq_sub
  have hzero : U 0 = z₀ := by simp [U]
  change _ = ‖U t‖^2 - ‖U 0‖^2 at hFTC
  rw [hzero] at hFTC
  have he : (∫ s in 0..t, deriv (fun s => ‖U s‖^2) s) =
      ∫ s in 0..t, 2 * ⟪U s,d s⟫_ℝ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hdt.ae_hasDerivAt_integral] with s h hs
    have hder : HasDerivAt U (d s) s := (h (uIoc_subset_uIcc hs) 0 left_mem_uIcc).const_add z₀
    exact hder.norm_sq.deriv
  rw [← he,hFTC]
  ring

private theorem complex_primitive_energy {d : ℝ → ℂ} {T t : ℝ}
    (hd : IntervalIntegrable d volume 0 T) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    let U := fun s => ∫ r in 0..s, d r
    ‖U t‖^2 = ∫ s in 0..t, 2 * ⟪U s, d s⟫_ℝ := by
  simpa only [zero_add,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
    complex_primitive_energy_from_initial 0 hd hT ht

/-- Parseval energy identity with zero initial trace. The inputs are the weak
equation and both weak derivative identities on individual Fourier modes.
The representative of the squared norm is obtained from these tests. -/
theorem energy_from_fourier_modes [Countable ι] (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T)
    (u X Y J K : ℝ → H) (l m : ι → ℝ)
    (hX : MemLp X 2 (volume.restrict (Ioc 0 T))) (hY : MemLp Y 2 (volume.restrict (Ioc 0 T)))
    (hJ : MemLp J 2 (volume.restrict (Ioc 0 T))) (hK : MemLp K 2 (volume.restrict (Ioc 0 T)))
    (hgrad : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ⟪b i,X t⟫_ℂ = (l i:ℂ)*Complex.I*⟪b i,u t⟫_ℂ ∧
      ⟪b i,Y t⟫_ℂ = (m i:ℂ)*Complex.I*⟪b i,u t⟫_ℂ)
    (heq : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ⟪b i,u t⟫_ℂ =
      ∫ s in 0..t, ((l i:ℂ)*Complex.I*⟪b i,J s⟫_ℂ + (m i:ℂ)*Complex.I*⟪b i,K s⟫_ℂ)/2) :
    let V := fun t => -((⟪X t,J t⟫_ℂ).re + (⟪Y t,K t⟫_ℂ).re)
    let E := fun t => ∫ s in 0..t, V s
    AbsolutelyContinuousOnInterval E 0 T ∧ E 0 = 0 ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖u t‖^2 = E t) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv E t = V t := by
  intro V E
  let μ := volume.restrict (Ioc 0 T)
  let c := mode b
  let d := fun i t => ((l i:ℂ)*Complex.I*c i (J t) + (m i:ℂ)*Complex.I*c i (K t))/2
  let U := fun i t => ∫ s in 0..t, d i s
  let v := fun i t => -(pair (c i (X t)) (c i (J t)) + pair (c i (Y t)) (c i (K t)))
  let B := fun i t => ‖c i (X t)‖^2 + ‖c i (J t)‖^2 + ‖c i (Y t)‖^2 + ‖c i (K t)‖^2
  let S := fun t => ‖X t‖^2 + ‖J t‖^2 + ‖Y t‖^2 + ‖K t‖^2
  have hB (t : ℝ) : HasSum (fun i => B i t) (S t) :=
    (((sum_sq b _).add (sum_sq b _)).add (sum_sq b _)).add (sum_sq b _)
  have hsum (t : ℝ) : HasSum (fun i => v i t) (V t) :=
    ((sum_pair b _ _).add (sum_pair b _ _)).neg
  have hS : Integrable S μ := ((((hX.integrable_norm_pow (by norm_num)).add (hJ.integrable_norm_pow (by norm_num))).add
    (hY.integrable_norm_pow (by norm_num))).add (hK.integrable_norm_pow (by norm_num)))
  have hc (i : ι) : Continuous (c i) := (innerSL ℂ (b i)).continuous
  have hvmeas (i : ι) : AEStronglyMeasurable (v i) μ := by
    have hp (f g : ℝ → H) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
        AEStronglyMeasurable (fun t => pair (c i (f t)) (c i (g t))) μ :=
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((Complex.continuous_conj.comp_aestronglyMeasurable ((hc i).comp_aestronglyMeasurable hf.aestronglyMeasurable)).mul
          ((hc i).comp_aestronglyMeasurable hg.aestronglyMeasurable)))
    exact ((hp X J hX hJ).add (hp Y K hY hK)).neg
  have hvbound (i : ι) (t : ℝ) : ‖v i t‖ ≤ B i t := by
    have hh (z w : ℂ) : |pair z w| ≤ ‖z‖ * ‖w‖ := by
      simpa only [pair,norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (conj z*w)
    dsimp only [v,B]
    rw [norm_neg,Real.norm_eq_abs]
    refine (abs_add_le ..).trans ?_
    nlinarith only [hh (c i (X t)) (c i (J t)),hh (c i (Y t)) (c i (K t)),
      sq_nonneg (‖c i (X t)‖-‖c i (J t)‖),sq_nonneg (‖c i (Y t)‖-‖c i (K t)‖),
      sq_nonneg ‖c i (X t)‖,sq_nonneg ‖c i (J t)‖,sq_nonneg ‖c i (Y t)‖,sq_nonneg ‖c i (K t)‖]
  have hV : IntervalIntegrable V volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hi (f g : ℝ → H) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
        Integrable (fun t => ⟪f t,g t⟫_ℂ) μ :=
      (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
        (ae_of_all _ (fun t => norm_inner_le_norm (f t) (g t)))
    exact ((hi X J hX hJ).re.add (hi Y K hY hK).re).neg
  refine ⟨hV.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc, by simp [E], ?_, ?_⟩
  · have hd (i : ι) : IntervalIntegrable (d i) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have h (f : ℝ → H) (hf : MemLp f 2 μ) : Integrable (fun t => c i (f t)) μ :=
        (innerSL ℂ (b i)).integrable_comp (hf.integrable (by norm_num))
      exact (((h J hJ).const_mul _).add ((h K hK).const_mul _)).div_const _
    have hmode (i : ι) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖U i t‖^2 = ∫ s in 0..t, v i s := by
      have hFTC := complex_primitive_energy (hd i) hT ht
      change ‖U i t‖^2 = ∫ s in 0..t, 2 * ⟪U i s, d i s⟫_ℝ at hFTC
      rw [hFTC,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
      apply integral_congr_ae
      have restrict {p : ℝ → Prop} (hp : ∀ᵐ s ∂μ, p s) : ∀ᵐ s ∂volume.restrict (Ioc 0 t), p s :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hp
      filter_upwards [restrict (heq i),restrict (hgrad i)] with s he hg
      change c i (u s) = U i s at he
      change c i (X s) = _ ∧ c i (Y s) = _ at hg
      dsimp only [v,d]
      rw [← he,hg.1,hg.2]
      exact mode_balance ..
    filter_upwards [ae_all_iff.2 heq,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht'.2
    have hBt : Integrable (fun s => ∑' i, B i s) (volume.restrict (Ioc 0 t)) := by
      simpa only [fun s => (hB s).tsum_eq] using hS.mono_measure (Measure.restrict_mono_set _ hsub)
    have hlim := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 t)) B
      (fun i => (hvmeas i).mono_measure (Measure.restrict_mono_set _ hsub))
      (fun i => ae_of_all _ (hvbound i)) (ae_of_all _ (fun s => (hB s).summable))
      hBt (ae_of_all _ hsum)
    change _ = ∫ s in 0..t, V s
    rw [intervalIntegral.integral_of_le ht'.1.le]
    apply (sum_sq b (u t)).unique
    apply hlim.congr_fun
    intro i
    have hi : mode b i (u t) = U i t := ht i
    rw [← intervalIntegral.integral_of_le ht'.1.le, ← hmode i t ⟨ht'.1.le,ht'.2⟩, ← hi]
  · filter_upwards [ae_restrict_of_ae hV.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioc]
      with t hd ht
    exact (hd (by rw [uIcc_of_le hT]; exact ⟨ht.1.le,ht.2⟩) 0 left_mem_uIcc).deriv


/-- The spatial energy and the initial coefficients give a continuous
Hilbert-space representative, including at the endpoints. -/
theorem continuous_representative_from_fourier_modes [Countable ι]
    (b : HilbertBasis ι ℂ H) {T : ℝ} (hT : 0 ≤ T)
    (u X Y J K : ℝ → H) (u₀ : H) (l m : ι → ℝ)
    (hX : MemLp X 2 (volume.restrict (Ioc 0 T))) (hY : MemLp Y 2 (volume.restrict (Ioc 0 T)))
    (hJ : MemLp J 2 (volume.restrict (Ioc 0 T))) (hK : MemLp K 2 (volume.restrict (Ioc 0 T)))
    (hgrad : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ⟪b i,X t⟫_ℂ = (l i:ℂ)*Complex.I*⟪b i,u t⟫_ℂ ∧
      ⟪b i,Y t⟫_ℂ = (m i:ℂ)*Complex.I*⟪b i,u t⟫_ℂ)
    (heq : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ⟪b i,u t⟫_ℂ = ⟪b i,u₀⟫_ℂ+
      ∫ s in 0..t, ((l i:ℂ)*Complex.I*⟪b i,J s⟫_ℂ + (m i:ℂ)*Complex.I*⟪b i,K s⟫_ℂ)/2) :
    ∃ U : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0=u₀ ∧ U=ᵐ[volume.restrict (Ioc 0 T)] u := by
  let μ := volume.restrict (Ioc 0 T)
  let c := mode b
  let d := fun i t => ((l i:ℂ)*Complex.I*c i (J t) + (m i:ℂ)*Complex.I*c i (K t))/2
  let U := fun i t => c i u₀+∫ s in 0..t, d i s
  let B := fun i t => ‖c i (X t)‖^2+‖c i (J t)‖^2+‖c i (Y t)‖^2+‖c i (K t)‖^2
  let S := fun t => ‖X t‖^2+‖J t‖^2+‖Y t‖^2+‖K t‖^2
  let C := fun i => ‖c i u₀‖^2+(∫ t, B i t ∂μ)
  have hB (t : ℝ) : HasSum (fun i => B i t) (S t) :=
    (((sum_sq b _).add (sum_sq b _)).add (sum_sq b _)).add (sum_sq b _)
  have hB₀ (i : ι) (t : ℝ) : 0≤B i t := by dsimp [B]; positivity
  have hSi : Integrable S μ := (((hX.integrable_norm_pow (by norm_num)).add
    (hJ.integrable_norm_pow (by norm_num))).add (hY.integrable_norm_pow (by norm_num))).add
    (hK.integrable_norm_pow (by norm_num))
  have hm (i : ι) (f : ℝ → H) (hf : MemLp f 2 μ) :
      AEStronglyMeasurable (fun t => c i (f t)) μ :=
    (innerSL ℂ (b i)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have mB (i : ι) : AEStronglyMeasurable (B i) μ :=
    (((((hm i X hX).norm.pow 2).add ((hm i J hJ).norm.pow 2)).add ((hm i Y hY).norm.pow 2)).add
      ((hm i K hK).norm.pow 2))
  have iB (i : ι) : Integrable (B i) μ :=
    hSi.mono' (mB i) (ae_of_all _ (fun t => by
      rw [Real.norm_of_nonneg (hB₀ i t),← (hB t).tsum_eq]
      exact (hB t).summable.le_tsum i (fun j _ => hB₀ j t)))
  have hCs : Summable C := ((sum_sq b u₀).add
    (hasSum_integral_of_dominated_convergence B mB
      (fun i => ae_of_all _ (fun t => by rw [Real.norm_of_nonneg (hB₀ i t)]))
      (ae_of_all _ (fun t => (hB t).summable))
      (by simpa only [fun t => (hB t).tsum_eq] using hSi) (ae_of_all _ hB))).summable
  have hd (i : ι) : IntervalIntegrable (d i) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have h (f : ℝ → H) (hf : MemLp f 2 μ) : Integrable (fun t => c i (f t)) μ :=
      (innerSL ℂ (b i)).integrable_comp (hf.integrable (by norm_num))
    exact (((h J hJ).const_mul _).add ((h K hK).const_mul _)).div_const _
  have hU (i : ι) : ContinuousOn (U i) (Icc 0 T) := by
    have hh := intervalIntegral.continuousOn_primitive_interval' (hd i) (a := 0) left_mem_uIcc
    change ContinuousOn (fun t => c i u₀+∫ s in 0..t, d i s) (Icc 0 T)
    exact continuousOn_const.fun_add (by simpa only [uIcc_of_le hT] using hh)
  have hbound (t : ℝ) (ht : t∈Icc 0 T) (i : ι) : ‖U i t‖^2≤C i := by
    have hFTC := complex_primitive_energy_from_initial (c i u₀) (hd i) hT ht
    change ‖U i t‖^2=‖c i u₀‖^2+(∫ s in 0..t, 2*⟪U i s,d i s⟫_ℝ) at hFTC
    rw [hFTC]
    apply add_le_add le_rfl
    rw [intervalIntegral.integral_of_le ht.1]
    have hs : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have iD : IntegrableOn (d i) (Ioc 0 t) := by
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (hd i)).mono_set hs
    have hUc : ContinuousOn (U i) (Icc 0 t) := (hU i).mono (Icc_subset_Icc_right ht.2)
    have hI : Integrable (fun s => 2*⟪U i s,d i s⟫_ℝ) (volume.restrict (Ioc 0 t)) := by
      obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hUc
      have hUmeas : AEStronglyMeasurable (U i) (volume.restrict (Ioc 0 t)) :=
        (hUc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hix : Integrable (fun s => ⟪U i s,d i s⟫_ℝ) (volume.restrict (Ioc 0 t)) := by
        apply (iD.norm.const_mul D).mono' (hUmeas.inner iD.aestronglyMeasurable)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (norm_inner_le_norm (U i s) (d i s)).trans
          (mul_le_mul_of_nonneg_right (hD s (Ioc_subset_Icc_self hs)) (norm_nonneg _))
      exact hix.const_mul 2
    have h₁ := integral_mono_ae hI ((iB i).mono_measure (Measure.restrict_mono_set _ hs)) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (hgrad i),
        ae_restrict_of_ae_restrict_of_subset hs (heq i)] with s hgs hes
      change c i (u s)=U i s at hes
      change c i (X s)=(l i:ℂ)*Complex.I*c i (u s) ∧
        c i (Y s)=(m i:ℂ)*Complex.I*c i (u s) at hgs
      dsimp only [d,B]
      rw [← hes,mode_balance,← hgs.1,← hgs.2]
      have hp (z w : ℂ) : |pair z w|≤‖z‖*‖w‖ := by
        simpa only [pair,norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (conj z*w)
      nlinarith only [(neg_le_abs _).trans (hp (c i (X s)) (c i (J s))),
        (neg_le_abs _).trans (hp (c i (Y s)) (c i (K s))),
        sq_nonneg (‖c i (X s)‖-‖c i (J s)‖),sq_nonneg (‖c i (Y s)‖-‖c i (K s)‖),
        sq_nonneg ‖c i (X s)‖,sq_nonneg ‖c i (J s)‖,sq_nonneg ‖c i (Y s)‖,sq_nonneg ‖c i (K s)‖])
    exact h₁.trans (setIntegral_mono_set (iB i) (ae_of_all _ (hB₀ i)) hs.eventuallyLE)
  obtain ⟨W,hW,he⟩ := continuousOn_hilbert_of_modes b (Icc 0 T) U C hCs hU hbound
  refine ⟨W,hW,?_,?_⟩
  · apply b.repr.injective
    ext i
    rw [b.repr_apply_apply,b.repr_apply_apply,he 0 ⟨le_rfl,hT⟩ i]
    simp [U,c,mode]
  · filter_upwards [ae_all_iff.2 heq,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply,b.repr_apply_apply,he t (Ioc_subset_Icc_self ht') i]
    exact (ht i).symm


/-- The two real time tests identify the integral evolution of a
complex mode with its original, possibly nonzero, initial value. -/
theorem primitive_of_distributional_mode_from_initial {T : ℝ} (hT : 0 < T) (z d : ℝ → ℂ)
    (hz : ContinuousOn z (Icc 0 T)) (hd : IntervalIntegrable d volume 0 T)
    (hw : ∀ A : ℂ →L[ℝ] ℝ, ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 T →
      -(∫ t, A (z t) * deriv (φ : ℝ → ℝ) t) = ∫ t, A (d t)*φ t) :
    ∀ t ∈ Icc 0 T, z t = z 0+(∫ s in 0..t, d s) := by
  intro t ht
  have he (A : ℂ →L[ℝ] ℝ) : A (z t) = A (z 0+(∫ s in 0..t, d s)) := by
    have hh := continuous_weak_time_integral (fun t => A (z t)) (fun t => A (d t)) 0 T hT
      (A.continuous.comp_continuousOn hz) ⟨A.integrable_comp hd.1, A.integrable_comp hd.2⟩ (hw A) t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
      exact Icc_subset_Icc_right ht.2
    simpa only [map_add,A.intervalIntegral_comp_comm (hd.mono_set hsub)] using hh
  exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)

/-- Joint interpretation of the sine and cosine time tests with zero
initial trace. -/
theorem primitive_of_distributional_mode {T : ℝ} (hT : 0 < T) (z d : ℝ → ℂ)
    (hz : ContinuousOn z (Icc 0 T)) (h₀ : z 0 = 0) (hd : IntervalIntegrable d volume 0 T)
    (hw : ∀ A : ℂ →L[ℝ] ℝ, ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 T →
      -(∫ t, A (z t) * deriv (φ : ℝ → ℝ) t) = ∫ t, A (d t)*φ t) :
    ∀ t ∈ Icc 0 T, z t = ∫ s in 0..t, d s := by
  simpa only [h₀,zero_add] using primitive_of_distributional_mode_from_initial hT z d hz hd hw

/-- Uniqueness from the projected divergence equation and its two coercive
flux pairings. The zero energy trace and its absolute continuity are proved here. -/
theorem zero_difference_of_fourier_flux_bounds [Countable ι] (b : HilbertBasis ι ℂ H)
    {T A B C D : ℝ} (hT : 0 < T) (hA : 0 < A) (hB : 0 < B)
    (u X Y J K : ℝ → H) (g : ℝ → ℝ) (l m : ι → ℝ)
    (hX : MemLp X 2 (volume.restrict (Ioc 0 T))) (hY : MemLp Y 2 (volume.restrict (Ioc 0 T)))
    (hJ : MemLp J 2 (volume.restrict (Ioc 0 T))) (hK : MemLp K 2 (volume.restrict (Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T)))
    (hgrad : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ⟪b i,X t⟫_ℂ = (l i:ℂ)*Complex.I*⟪b i,u t⟫_ℂ ∧
      ⟪b i,Y t⟫_ℂ = (m i:ℂ)*Complex.I*⟪b i,u t⟫_ℂ)
    (heq : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ⟪b i,u t⟫_ℂ =
      ∫ s in 0..t, ((l i:ℂ)*Complex.I*⟪b i,J s⟫_ℂ + (m i:ℂ)*Complex.I*⟪b i,K s⟫_ℂ)/2)
    (hprice : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      A*‖X t‖^2 - C*(1+g t)*‖u t‖*‖X t‖ ≤ (⟪X t,J t⟫_ℂ).re)
    (hfactor : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      B*‖Y t‖^2 - D*‖u t‖*‖Y t‖ ≤ (⟪Y t,K t⟫_ℂ).re) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t = 0 := by
  let V := fun t => -((⟪X t,J t⟫_ℂ).re + (⟪Y t,K t⟫_ℂ).re)
  let E := fun t => ∫ s in 0..t, V s
  obtain ⟨hac,h₀,he,hd⟩ := energy_from_fourier_modes b hT.le u X Y J K l m hX hY hJ hK hgrad heq
  change AbsolutelyContinuousOnInterval E 0 T at hac
  have hn : ∀ t ∈ Icc 0 T, 0 ≤ E t := by
    have hc : ContinuousOn E (Icc 0 T) := by simpa only [uIcc_of_le hT.le] using hac.continuousOn
    have hh : E =ᵐ[volume.restrict (Icc 0 T)] fun t => max (E t) 0 := by
      rw [← restrict_Ioc_eq_restrict_Icc]
      filter_upwards [he] with t ht
      change ‖u t‖^2 = E t at ht
      exact (max_eq_left (ht ▸ sq_nonneg ‖u t‖)).symm
    have hmax := Measure.eqOn_Icc_of_ae_eq volume hT.ne hh hc ((continuous_id.max continuous_const).comp_continuousOn hc)
    exact fun t ht => (hmax ht) ▸ le_max_right (E t) 0
  have hzero := zero_energy_of_1526 hT.le (c := min A B/2) (C := C^2/A+D^2/(2*B))
    (by positivity) E (fun t => ‖X t‖^2+‖Y t‖^2) g hac hg h₀ hn
    (ae_of_all _ (fun t => add_nonneg (sq_nonneg _) (sq_nonneg _))) (by
      filter_upwards [hprice,hfactor,he,hd] with t hp hf he hd
      change ‖u t‖^2 = E t at he
      change deriv E t = V t at hd
      rw [← he,hd]
      apply absorb_energy_errors hA hB
      dsimp only [V]
      linarith only [hp,hf])
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t he ht
  have hh : ‖u t‖^2 = 0 := he.trans (hzero t ⟨ht.1.le,ht.2⟩)
  simpa using hh

end LSV.CommonMarginal
