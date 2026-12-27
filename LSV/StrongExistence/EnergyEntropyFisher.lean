/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyEntropyRegularization
import LSV.StrongExistence.PeriodicEntropyMoment

/-! Fisher integrability and weighted drift estimates used to remove
the regularization in Lemma 15.14. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal Topology

noncomputable section

namespace LSV

/-- A bounded price marginal controls the drift squared against the
density if the logarithmic-moment derivative is in time–price L². -/
theorem conditional_energy_drift_squared_integrable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p D : X × Y → ℝ) (q m : X → ℝ) (Q B : ℝ)
    (hp : MemLp p 2 (μ.prod ν)) (hm : MemLp m 2 μ) (hn : 0 ≤ᵐ[μ.prod ν] p)
    (hD : AEStronglyMeasurable D (μ.prod ν))
    (hq : ∀ᵐ x ∂μ, q x≤Q ∧ (∫ y, p (x,y) ∂ν)=q x)
    (hDb : ∀ᵐ w ∂μ.prod ν, |D w|≤B*(1+|m w.1|)) :
    Integrable (fun w => (D w)^2*p w) (μ.prod ν) := by
  have hF : Integrable (fun x => (1+|m x|)^2) μ := by
    have hN : MemLp (fun x => |m x|) 2 μ := by simpa only [Real.norm_eq_abs] using hm.norm
    exact ((memLp_const (1:ℝ)).add hN).integrable_sq
  have hi := integrable_fibre_weighted _ p Q hF hp.aestronglyMeasurable hn
    (hp.integrable (by norm_num)).prod_right_ae (hq.mono (fun x hx => hx.2 ▸ hx.1))
  have ih := hi.const_mul (B^2)
  apply ih.mono' ((hD.pow 2).mul hp.aestronglyMeasurable)
  filter_upwards [hn,hDb] with w hn hb
  change 0 ≤ p w at hn
  change ‖(D w)^2*p w‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hn)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow] at hh
  exact (mul_le_mul_of_nonneg_right hh hn).trans_eq (by ring)

/-- The factor-mass bound and the bound on the conditional density
give the two weighted drift controls used in (15.42) and (15.43). -/
theorem conditional_energy_drift_integrable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p D : X × Y → ℝ) (q m : X → ℝ) (Q P B : ℝ)
    (hp : MemLp p 2 (μ.prod ν)) (hm : MemLp m 2 μ) (hn : 0 ≤ᵐ[μ.prod ν] p)
    (hD : AEStronglyMeasurable D (μ.prod ν))
    (hq : ∀ᵐ x ∂μ, 0<q x ∧ q x≤Q ∧ (∫ y, p (x,y) ∂ν)=q x)
    (hπ : ∀ᵐ x ∂μ, (∫ y, (p (x,y)/q x)^2 ∂ν)≤P^2)
    (hDb : ∀ᵐ w ∂μ.prod ν, |D w|≤B*(1+|m w.1|)) :
    MemLp (fun w => D w*p w) 2 (μ.prod ν) ∧
    Integrable (fun w => (D w)^2*p w) (μ.prod ν) := by
  have m₂ := memLp_conditional_density_price_product m q p Q P hm hp
    (hq.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)) hπ
  have m' : MemLp (fun w : X × Y => B*(p w+|m w.1*p w|)) 2 (μ.prod ν) := by
    have hh : MemLp (fun w : X × Y => |m w.1*p w|) 2 (μ.prod ν) := by
      simpa only [Real.norm_eq_abs] using m₂.norm
    exact (hp.add hh).const_mul B
  refine ⟨m'.mono' (hD.mul hp.aestronglyMeasurable) ?_,?_⟩
  · filter_upwards [hn,hDb] with w hn hb
    change 0 ≤ p w at hn
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hn,abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_right hb hn).trans_eq (by ring)
  · exact conditional_energy_drift_squared_integrable μ ν p D q m Q B hp hm hn hD
      (hq.mono (fun _ h => h.2)) hDb


/-- Young's inequality for the weighted drift in the regularized
logarithmic test. -/
theorem energyEntropy_regularized_drift_bound {ε κ p Dx Dy X Y : ℝ}
    (hε : 0<ε) (hκ : 0<κ) (hp : 0≤p) :
    |p/(p+ε)*(Dx*X+Dy*Y)| ≤
      κ/2*((X^2+Y^2)/(p+ε))+(Dx^2+Dy^2)*p/(2*κ) := by
  have hpos : 0<p+ε := add_pos_of_nonneg_of_pos hp hε
  have hD (d g : ℝ) : p/(p+ε)*|d*g| ≤
      κ/2*(g^2/(p+ε))+d^2*p/(2*κ) := by
    rw [abs_mul]
    have hm := sq_nonneg (κ*|g|-p*|d|)
    have hmul := mul_nonneg (mul_nonneg hp hε.le) (sq_nonneg d)
    have hsqg : |g|^2=g^2 := sq_abs g
    have hsqd : |d|^2=d^2 := sq_abs d
    have hs : p * |d| * |g| * (2*κ) ≤ κ^2*g^2+d^2*p*(p+ε) := by
      nlinarith only [hm,hmul,congrArg (fun u => κ^2*u) hsqg,congrArg (fun u => p^2*u) hsqd]
    apply (mul_le_mul_iff_right₀ (show 0<2*κ*(p+ε) by positivity)).mp
    convert hs using 1 <;> field_simp [hpos.ne',hκ.ne']
  rw [abs_mul,abs_of_nonneg (div_nonneg hp hpos.le)]
  calc
    _ ≤ p/(p+ε)*(|Dx*X|+|Dy*Y|) :=
      mul_le_mul_of_nonneg_left (abs_add_le ..) (div_nonneg hp hpos.le)
    _ ≤ (κ/2*(X^2/(p+ε))+Dx^2*p/(2*κ))+(κ/2*(Y^2/(p+ε))+Dy^2*p/(2*κ)) := by
      rw [mul_add]
      exact add_le_add (hD Dx X) (hD Dy Y)
    _ = _ := by ring

/-- A uniform bound on the regularized Fisher integrals gives the
unregularized Fisher integral, with division set to zero at density zero. -/
theorem integrable_fisher_ratio_of_regularized {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p G : X → ℝ) (hp : AEMeasurable p μ) (hG : Integrable G μ)
    (hn : 0 ≤ᵐ[μ] p) (hGn : 0 ≤ᵐ[μ] G) (C : ℝ)
    (hb : ∀ ε : ℝ, 0<ε → ε≤1 → (∫ z, G z/(p z+ε) ∂μ)≤C) :
    Integrable (fun z => G z/p z) μ := by
  let e := fun n : ℕ => 1/((n:ℝ)+1)
  let F := fun (n : ℕ) (z : X) => G z/(p z+e n)
  have he (n : ℕ) : 0<e n ∧ e n≤1 := ⟨by dsimp [e]; positivity,by
    dsimp [e]
    have hh : 0<(n:ℝ)+1 := by positivity
    exact (div_le_iff₀ hh).2 (by simp)⟩
  have me (n : ℕ) : AEMeasurable (F n) μ := hG.aemeasurable.div (hp.add aemeasurable_const)
  have hm (n : ℕ) : Integrable (F n) μ := by
    apply (hG.norm.const_mul (e n)⁻¹).mono' (me n).aestronglyMeasurable
    filter_upwards [hn] with z hz
    change 0≤p z at hz
    have hh := add_pos_of_nonneg_of_pos hz (he n).1
    change ‖G z/(p z+e n)‖ ≤ (e n)⁻¹*‖G z‖
    rw [norm_div,Real.norm_of_nonneg hh.le,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (he n).1 (le_add_of_nonneg_left hz)) (norm_nonneg _)
  have hnn (n : ℕ) : 0 ≤ᵐ[μ] F n :=
    (hn.and hGn).mono (fun z hz => div_nonneg hz.2 (add_nonneg hz.1 (he n).1.le))
  have hl (n : ℕ) : (∫⁻ z, ENNReal.ofReal (F n z) ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hm n) (hnn n)]
    exact ENNReal.ofReal_le_ofReal (hb _ (he n).1 (he n).2)
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpoint : ∀ᵐ z ∂μ, ENNReal.ofReal (G z/p z) ≤
      liminf (fun n => ENNReal.ofReal (F n z)) atTop := by
    filter_upwards [hn] with z hz
    by_cases h : p z=0
    · simp [h]
    have hz' : Tendsto (fun n => F n z) atTop (𝓝 (G z/p z)) := by
      change Tendsto ((fun _ : ℕ => G z) / (fun n => p z+e n)) atTop (𝓝 (G z/p z))
      simpa only [add_zero] using tendsto_const_nhds.div (tendsto_const_nhds.add hlim)
        (by simpa only [add_zero] using h : p z+0≠0)
    rw [(ENNReal.tendsto_ofReal hz').liminf_eq]
  have hle : (∫⁻ z, ENNReal.ofReal (G z/p z) ∂μ) ≤ ENNReal.ofReal C :=
    (lintegral_mono_ae hpoint).trans ((lintegral_liminf_le' (fun n => (me n).ennreal_ofReal)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hl).frequently))
  exact ⟨(hG.aemeasurable.div hp).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal ((hn.and hGn).mono (fun _ h => div_nonneg h.2 h.1))).2
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩

/-- The regularized logarithmic balance and the weighted drift bound
give finite Fisher energy, using only the two L² endpoint densities. -/
theorem energyEntropy_fisher_of_regularized_balance
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} [IsFiniteMeasure ν] {μ : Measure Z}
    (p₀ pₜ : X → ℝ) (p G gx gy dx dy : Z → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (i₀ : MemLp p₀ 2 ν) (iₜ : MemLp pₜ 2 ν) (n₀ : 0 ≤ᵐ[ν] p₀) (nₜ : 0 ≤ᵐ[ν] pₜ)
    (mp : AEMeasurable p μ) (np : 0 ≤ᵐ[μ] p)
    (hx : MemLp gx 2 μ) (hy : MemLp gy 2 μ) (iG : Integrable G μ)
    (mdx : AEMeasurable dx μ) (mdy : AEMeasurable dy μ)
    (iD : Integrable (fun z => (dx z^2+dy z^2)*p z) μ)
    (hG : ∀ᵐ z ∂μ, κ*(gx z^2+gy z^2)≤G z)
    (hw : ∀ ε : ℝ, 0<ε → ε≤1 →
      (∫ x, energyEntropyBeta ε (pₜ x) ∂ν)-(∫ x, energyEntropyBeta ε (p₀ x) ∂ν) =
        -(∫ z, G z/(p z+ε)+p z/(p z+ε)*(dx z*gx z+dy z*gy z) ∂μ)) :
    Integrable (fun z => (gx z^2+gy z^2)/p z) μ := by
  let S := fun z => gx z^2+gy z^2
  let W := fun z => (dx z^2+dy z^2)*p z/(2*κ)
  let H := fun x => 3+2*p₀ x^2
  have iS : Integrable S μ := hx.integrable_sq.add hy.integrable_sq
  have iW : Integrable W μ := iD.div_const _
  have iH : Integrable H ν := (integrable_const 3).add (i₀.integrable_sq.const_mul 2)
  have nS : ∀ z, 0≤S z := fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)
  let C := ((∫ x, H x ∂ν)-(∫ _ : X, (-1:ℝ) ∂ν)+(∫ z, W z ∂μ))/(κ/2)
  refine integrable_fisher_ratio_of_regularized p S mp iS np (ae_of_all _ nS) C ?_
  intro ε hε hε₁
  let F := fun z => S z/(p z+ε)
  let Q := fun z => G z/(p z+ε)+p z/(p z+ε)*(dx z*gx z+dy z*gy z)
  have iR (f : Z → ℝ) (hf : Integrable f μ) (hn : ∀ᵐ z ∂μ, 0 ≤ f z) :
      Integrable (fun z => f z/(p z+ε)) μ := by
    refine (hf.div_const ε).mono' (hf.aemeasurable.div (mp.add aemeasurable_const)).aestronglyMeasurable ?_
    filter_upwards [np,hn] with z hz hfn
    rw [Real.norm_of_nonneg (div_nonneg hfn (add_nonneg hz hε.le))]
    exact div_le_div_of_nonneg_left hfn hε (le_add_of_nonneg_left hz)
  have iF : Integrable F μ := iR _ iS (ae_of_all _ nS)
  have iGε := iR G iG (hG.mono (fun z h => (mul_nonneg hκ.le (nS z)).trans h))
  have hl : Integrable (fun z => p z/(p z+ε)*(dx z*gx z+dy z*gy z)) μ := by
    have hm := (mp.div (mp.add (aemeasurable_const (b := ε)))).mul
      ((mdx.mul hx.aemeasurable).add (mdy.mul hy.aemeasurable))
    refine ((iF.const_mul (κ/2)).add iW).mono' hm.aestronglyMeasurable ?_
    filter_upwards [np] with z hz
    rw [Real.norm_eq_abs]
    exact energyEntropy_regularized_drift_bound hε hκ hz
  have hQ : (∫ z, (κ/2)*F z-W z ∂μ) ≤ ∫ z, Q z ∂μ := by
    refine integral_mono_ae ((iF.const_mul (κ/2)).sub iW) (iGε.add hl) ?_
    filter_upwards [np,hG] with z hz hGz
    have h₁ := div_le_div_of_nonneg_right hGz (add_nonneg hz hε.le)
    have h₂ := neg_abs_le (p z/(p z+ε)*(dx z*gx z+dy z*gy z))
    have h₃ := energyEntropy_regularized_drift_bound (Dx := dx z) (Dy := dy z)
      (X := gx z) (Y := gy z) hε hκ hz
    change (κ/2)*F z-W z≤Q z
    dsimp [Q,F,S,W] at *
    rw [mul_div_assoc] at h₁
    linarith only [h₁,h₂,h₃]
  have h₀ : (∫ x, energyEntropyBeta ε (p₀ x) ∂ν) ≤ ∫ x, H x ∂ν := by
    refine integral_mono_ae ?_ iH (n₀.mono (fun _ hx =>
      (le_abs_self _).trans (energyEntropyBeta_bounds hε hε₁ hx).2))
    exact iH.mono' ((energyEntropyBeta_contDiff hε).continuous.comp_aestronglyMeasurable i₀.aestronglyMeasurable)
      (n₀.mono (fun x hx => by
        rw [Real.norm_eq_abs]
        exact (energyEntropyBeta_bounds hε hε₁ hx).2))
  have hₜ : (∫ _ : X, (-1:ℝ) ∂ν) ≤ ∫ x, energyEntropyBeta ε (pₜ x) ∂ν := by
    refine integral_mono_ae (integrable_const _) ?_ (nₜ.mono (fun _ hx =>
      (energyEntropyBeta_bounds hε hε₁ hx).1))
    exact ((integrable_const 3).add (iₜ.integrable_sq.const_mul 2)).mono'
      ((energyEntropyBeta_contDiff hε).continuous.comp_aestronglyMeasurable iₜ.aestronglyMeasurable)
      (nₜ.mono (fun x hx => by
        rw [Real.norm_eq_abs]
        exact (energyEntropyBeta_bounds hε hε₁ hx).2))
  rw [integral_sub (iF.const_mul _) iW,integral_const_mul] at hQ
  change _ ≤ C
  apply (le_div_iff₀ (by linarith : 0<κ/2)).2
  change (∫ z, F z ∂μ)*(κ/2)≤_
  linarith only [h₀,hₜ,hQ,hw ε hε hε₁]

/-- The regularized identity gives exactly the entropy difference once
the Fisher and weighted drift terms are known to be integrable. -/
theorem energyEntropy_balance_limit
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} [IsFiniteMeasure ν] {μ : Measure Z}
    (p₀ pₜ : X → ℝ) (p G D : Z → ℝ)
    (i₀ : MemLp p₀ 2 ν) (iₜ : MemLp pₜ 2 ν)
    (n₀ : 0 ≤ᵐ[ν] p₀) (nₜ : 0 ≤ᵐ[ν] pₜ)
    (hmass : (∫ x, pₜ x ∂ν)=∫ x, p₀ x ∂ν)
    (mp : AEMeasurable p μ) (np : 0 ≤ᵐ[μ] p)
    (iG : Integrable (fun z => G z/p z) μ) (iD : Integrable D μ)
    (hz : ∀ᵐ z ∂μ, p z=0 → G z=0 ∧ D z=0)
    (hw : ∀ ε : ℝ, 0<ε →
      (∫ x, energyEntropyBeta ε (pₜ x) ∂ν)-(∫ x, energyEntropyBeta ε (p₀ x) ∂ν) =
        -(∫ z, G z/(p z+ε)+p z/(p z+ε)*D z ∂μ)) :
    (∫ x, pₜ x*Real.log (pₜ x) ∂ν)-(∫ x, p₀ x*Real.log (p₀ x) ∂ν) =
      -(∫ z, G z/p z+D z ∂μ) := by
  let L := fun ε : ℝ =>
    (∫ x, energyEntropyBeta ε (pₜ x) ∂ν)-(∫ x, energyEntropyBeta ε (p₀ x) ∂ν)
  let F := fun z => G z/p z+D z
  let R := fun ε : ℝ => -(∫ z, p z/(p z+ε)*F z ∂μ)
  have he : L =ᶠ[𝓝[>] 0] R := by
    filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε from self_mem_nhdsWithin] with ε hε
    rw [show L ε=_ from hw ε hε]
    congr 1
    apply integral_congr_ae
    filter_upwards [hz] with z hz
    by_cases h : p z=0
    · simp [F,h,(hz h).1]
    · dsimp [F]
      rw [mul_add]
      congr 1
      field_simp [h]
  have hL := (tendsto_integral_energyEntropyBeta pₜ iₜ nₜ).sub
    (tendsto_integral_energyEntropyBeta p₀ i₀ n₀)
  have hR := (tendsto_integral_energyEntropy_ratio p F mp np (iG.add iD)
    (hz.mono (fun z hz h => by simp [F,h,(hz h).2]))).neg
  have hh := tendsto_nhds_unique (hL.congr' he) hR
  change (∫ x, pₜ x*Real.log (pₜ x)-pₜ x ∂ν)-(∫ x, p₀ x*Real.log (p₀ x)-p₀ x ∂ν) =
    -(∫ z, G z/p z+D z ∂μ) at hh
  rw [integral_sub (integrable_energyEntropy_density_log pₜ iₜ nₜ) (iₜ.integrable (by norm_num)),
    integral_sub (integrable_energyEntropy_density_log p₀ i₀ n₀) (i₀.integrable (by norm_num)),hmass] at hh
  linarith

end LSV
