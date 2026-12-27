/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.MeanSquare
import LSV.StrongExistence.FactorFirstPricePrefactor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The half-Hölder price modulus from the one-dimensional price
Sobolev section in Proposition 15.2. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section

namespace LSV

/-- Cauchy–Schwarz bounds the square of a Sobolev increment by its
length times the derivative energy on the enclosing interval. -/
theorem sq_sobolev_increment_le_energy {a b : ℝ} (u g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hFTC : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, u y-u x=∫ z in x..y, g z)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (u y-u x)^2 ≤ |y-x| * (∫ z in Icc a b, (g z)^2) := by
  suffices H : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (u y-u x)^2 ≤ |y-x| * (∫ z in Icc a b, (g z)^2) by
    rcases le_total x y with h | h
    · exact H x hx y hy h
    · rw [show (u y-u x)^2=(u x-u y)^2 by ring,abs_sub_comm y x]
      exact H y hy x hx h
  intro l hl r hr hle
  let μ := volume.restrict (Ioc l r)
  have hμ : μ ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono_set _ (fun z hz => ⟨hl.1.trans hz.1.le,hz.2.trans hr.2⟩)
  have H := hg.mono_measure hμ
  have I : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ := memLp_const _
  let U := H.toLp g
  let V := I.toLp (fun _ => 1)
  have he : ⟪U,V⟫_ℝ=(∫ z, g z ∂μ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H.coeFn_toLp,I.coeFn_toLp] with z h₁ h₂
    change ⟪U z,V z⟫_ℝ=g z
    rw [show U z=g z from h₁,show V z=1 from h₂,Real.inner_apply,mul_one]
  have hU : ‖U‖^2 = ∫ z, (g z)^2 ∂μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using toLp_two_norm_sq H
  have hV : ‖V‖^2 = r-l := by
    have hh : ‖V‖^2=∫ _ : ℝ, ‖(1:ℝ)‖^2 ∂μ := toLp_two_norm_sq I
    rw [hh,norm_one,one_pow,integral_const]
    simp [Measure.real,μ,Real.volume_Ioc,hle]
  have hCS : |u r-u l| ≤ ‖U‖*‖V‖ := by
    rw [hFTC l hl r hr,intervalIntegral.integral_of_le hle, ← he]
    exact abs_real_inner_le_norm U V
  have h := pow_le_pow_left₀ (abs_nonneg _) hCS 2
  rw [sq_abs,mul_pow,hU,hV,mul_comm] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact h.trans (mul_le_mul_of_nonneg_left (integral_mono_measure hμ
    (ae_of_all _ fun _ => sq_nonneg _) hg.integrable_sq) (sub_nonneg.mpr hle))

/-- The inverse square root of the calibrated moment retains the squared
half-Hölder bound on a compact logarithmic range. -/
theorem inverse_sqrt_sq_gap_of_log_sq_gap {K M N h s : ℝ} (hK : 0 ≤ K)
    (hM : 0 < M) (hN : 0 < N)
    (bM : Real.log M ∈ Icc (-K) K) (bN : Real.log N ∈ Icc (-K) K)
    (hgap : (Real.log M-Real.log N)^2≤h*s) :
    ((Real.sqrt M)⁻¹-(Real.sqrt N)⁻¹)^2 ≤ (Real.exp K/2)^2*(h*s) := by
  have exp_eq (r : ℝ) (hr : 0 < r) : Real.exp (-(Real.log r)/2)=(Real.sqrt r)⁻¹ := by
    rw [neg_div,Real.exp_neg,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hr]
    congr 2
    ring
  have e := abs_exp_sub_le_of_mem (R := K) (x := -(Real.log M)/2) (y := -(Real.log N)/2)
    (show -(Real.log M)/2 ∈ Icc (-K) K from ⟨by linarith [bM.2],by linarith [bM.1]⟩)
    (show -(Real.log N)/2 ∈ Icc (-K) K from ⟨by linarith [bN.2],by linarith [bN.1]⟩)
  rw [exp_eq _ hM,exp_eq _ hN,show -(Real.log M)/2-(-(Real.log N)/2) =
    -(Real.log M-Real.log N)/2 by ring,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at e
  have hSq := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs, ← mul_div_assoc, mul_div_right_comm, mul_pow, sq_abs] at hSq
  exact hSq.trans (mul_le_mul_of_nonneg_left hgap (sq_nonneg _))

/-- Product of two bounded half-Hölder paths, expressed on the
exponential price scale of Proposition 15.2. -/
theorem squared_price_diffusion_gap_of_half_holder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R x y C A H L : ℝ} (Kx Ky : E) (Fx Fy : ℝ) (hx : -R ≤ x) (hy : -R ≤ y)
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hKx : ‖Kx‖≤C) (hFy : |Fy|≤A)
    (hK : ‖Kx-Ky‖^2≤L*|x-y|) (hF : (Fx-Fy)^2≤H*|x-y|) :
    ‖Fx • Kx - Fy • Ky‖^2 ≤
      (2*(C^2*H+A^2*L)*Real.exp R)*|Real.exp x-Real.exp y| := by
  have split : Fx • Kx - Fy • Ky = (Fx-Fy) • Kx + Fy • (Kx-Ky) := by
    rw [sub_smul,smul_sub]
    abel
  have hn : ‖Fx • Kx - Fy • Ky‖ ≤ |Fx-Fy| * C + A*‖Kx-Ky‖ := by
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left hKx (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hFy (norm_nonneg _))
  have hs : (|Fx-Fy| * C+A*‖Kx-Ky‖)^2 ≤
      2*((|Fx-Fy| * C)^2+(A*‖Kx-Ky‖)^2) := by
    nlinarith only [sq_nonneg (|Fx-Fy| * C-A*‖Kx-Ky‖)]
  have hs' := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs
  rw [mul_pow,mul_pow,sq_abs] at hs'
  have hg := add_le_add (mul_le_mul_of_nonneg_right hF (sq_nonneg C))
    (mul_le_mul_of_nonneg_left hK (sq_nonneg A))
  calc
    _ ≤ 2*(H*|x-y| * C^2+A^2*(L*|x-y|)) := hs'.trans (mul_le_mul_of_nonneg_left hg (by norm_num))
    _ = (2*(C^2*H+A^2*L))*|x-y| := by ring
    _ ≤ (2*(C^2*H+A^2*L))*(Real.exp R*|Real.exp x-Real.exp y|) :=
      mul_le_mul_of_nonneg_left (log_price_distance_le_price_distance R x y hx hy) (by positivity)
    _ = _ := by ring

/-- The factor-first coefficient before multiplication by the inverse
moment root has a squared half-Hölder bound under (15.5). The other
price factors use their uniform Lipschitz bounds, at the same factor. -/
theorem factorFirstPricePrefactor_sq_gap_of_correlation_sq_gap {R m M V La Lv ρ : ℝ}
    (hR : 0 ≤ R) (hm : 0 < m) (hV : 0 ≤ V) (hLa : 0 ≤ La) (hLv : 0 ≤ Lv)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ C P : ℝ, 0 ≤ C ∧ 0 ≤ P ∧
      ∀ {x y a b u v r s j : ℝ}, x ∈ Icc (-R) R → y ∈ Icc (-R) R →
        a ∈ Icc m M → b ∈ Icc m M → |u| ≤ V → |v| ≤ V → |r| ≤ ρ → |s| ≤ ρ →
        |a-b| ≤ La*|x-y| → |u-v| ≤ Lv*|x-y| →
        0 ≤ j → (r-s)^2 ≤ j*|x-y| →
        ‖factorFirstPricePrefactor x a u r‖≤C ∧
        ‖factorFirstPricePrefactor x a u r-factorFirstPricePrefactor y b v s‖^2 ≤ P*(1+j)*|x-y| := by
  obtain ⟨C,L,hC,hL,bound⟩ :=
    factorFirstPricePrefactor_bounds (R := R) (M := M) hm hV hLa hLv (show (0:ℝ) ≤ 0 by rfl) hρ₀ hρ
  let G := 1+ρ/Real.sqrt (1-ρ^2)
  let A := Real.exp R*Real.sqrt M*V*G
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C,2*(L^2*(2*R)+A^2),hC,by positivity,?_⟩
  intro x y a b u v r s j hx hy ha hb hu hv hr hs hab huv hj hslope
  obtain ⟨hP,_,hGap⟩ := bound hx hy ha hb hu hv hr hr hab huv (by simp)
  have hc : ‖factorFirstCorrelation r-factorFirstCorrelation s‖ ≤ G*|r-s| := by
    rw [Prod.norm_def,max_le_iff]
    change |r-s|≤G*|r-s| ∧ |Real.sqrt (1-r^2)-Real.sqrt (1-s^2)|≤G*|r-s|
    have h₀ : 0 ≤ ρ/Real.sqrt (1-ρ^2) := by positivity
    unfold G
    rw [add_mul,one_mul]
    exact ⟨le_add_of_nonneg_right (mul_nonneg h₀ (abs_nonneg _)),
      (correlation_complement_abs_sub_le r s ρ hρ hr hs).trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  have hCorr :
      ‖factorFirstPricePrefactor y b v r-factorFirstPricePrefactor y b v s‖≤A*|r-s| := by
    unfold factorFirstPricePrefactor
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_nonneg (Real.exp_pos _).le,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hbnd : Real.exp y*Real.sqrt b*|v| ≤ Real.exp R*Real.sqrt M*V :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hy.2) (Real.sqrt_le_sqrt hb.2)
        (Real.sqrt_nonneg _) (Real.exp_pos _).le) hv (abs_nonneg _) (by positivity)
    exact (mul_le_mul hbnd hc (norm_nonneg _) (by positivity)).trans_eq (by unfold A; ring)
  have htri := dist_triangle (factorFirstPricePrefactor x a u r) (factorFirstPricePrefactor y b v r)
    (factorFirstPricePrefactor y b v s)
  simp only [dist_eq_norm] at htri
  have hn := htri.trans (add_le_add hGap hCorr)
  have h₁ : |x-y|≤2*R := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have h₂ : |x-y|^2≤(2*R)*|x-y| := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have hsq : ‖factorFirstPricePrefactor x a u r-factorFirstPricePrefactor y b v s‖^2 ≤
      2*(L^2*|x-y|^2+A^2*(r-s)^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    rw [← mul_pow,← sq_abs (r-s),← mul_pow]
    nlinarith only [sq_nonneg (L*|x-y|-A*|r-s|)]
  refine ⟨hP,hsq.trans ?_⟩
  have hh := add_le_add (mul_le_mul_of_nonneg_left h₂ (sq_nonneg L))
    (mul_le_mul_of_nonneg_left hslope (sq_nonneg A))
  apply (mul_le_mul_of_nonneg_left hh (by norm_num)).trans
  have hlr : 0 ≤ L^2*(2*R) := by positivity
  have hfinal : L^2*(2*R)+A^2*j≤(L^2*(2*R)+A^2)*(1+j) := by
    nlinarith only [sq_nonneg A, mul_nonneg hlr hj]
  calc
    _ = 2*(L^2*(2*R)+A^2*j)*|x-y| := by ring
    _ ≤ 2*((L^2*(2*R)+A^2)*(1+j))*|x-y| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfinal (by norm_num)) (abs_nonneg _)
    _ = _ := by ring

/-- The squared two-driver increment in (15.7). The energy of the
logarithmic moment and the squared correlation modulus enter linearly. -/
theorem triangular_exponential_price_diffusion_modulus
    {R a₀ a₁ v₀ v₁ M₀ M₁ La Lv ρ : ℝ} (hR : 0 ≤ R) (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (hM₀ : 0 < M₀) (hLa : 0 ≤ La) (hLv : 0 ≤ Lv) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {x y a b u v M N r s h j : ℝ}, x ∈ Icc (-R) R → y ∈ Icc (-R) R →
        a ∈ Icc a₀ a₁ → b ∈ Icc a₀ a₁ → u ∈ Icc v₀ v₁ → v ∈ Icc v₀ v₁ →
        M ∈ Icc M₀ M₁ → N ∈ Icc M₀ M₁ → |r| ≤ ρ → |s| ≤ ρ →
        |a-b| ≤ La*|x-y| → |u-v| ≤ Lv*|x-y| → 0 ≤ h → 0 ≤ j →
        (Real.log M-Real.log N)^2≤h*|x-y| → (r-s)^2≤j*|x-y| →
        let D := (Real.sqrt M)⁻¹ • factorFirstPricePrefactor x a (Real.sqrt u) r-
          (Real.sqrt N)⁻¹ • factorFirstPricePrefactor y b (Real.sqrt v) s
        D.1^2+D.2^2 ≤ C*(1+h+j)*|Real.exp x-Real.exp y| := by
  let L := (2*Real.sqrt v₀)⁻¹*Lv
  obtain ⟨C,P,hC,hP,hpref⟩ :=
    factorFirstPricePrefactor_sq_gap_of_correlation_sq_gap (m := a₀) (M := a₁)
      (V := Real.sqrt v₁) (La := La) (Lv := L) hR ha₀ (Real.sqrt_nonneg _) hLa (by dsimp [L]; positivity) hρ₀ hρ
  let K := max |Real.log M₀| |Real.log M₁|
  let Q := (Real.exp K/2)^2
  let A := (Real.sqrt M₀)⁻¹
  have hK : 0 ≤ K := (abs_nonneg _).trans (le_max_left ..)
  refine ⟨4*Real.exp R*(C^2*Q+A^2*P),by positivity,?_⟩
  intro x y a b u v M N r s h j hx hy ha hb hu hv hM hN hr hs hab huv hh hj hlog hcor D
  have ug (z : ℝ) (hz : z ∈ Icc v₀ v₁) : |Real.sqrt z|≤Real.sqrt v₁ := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hz.2
  have hdv : |Real.sqrt u-Real.sqrt v|≤L*|x-y| := by
    refine (sqrt_abs_sub_le_of_pos_lower hv₀ hu.1 hv.1).trans ?_
    unfold L
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left huv (by positivity)
  have bd (z : ℝ) (hz : z ∈ Icc M₀ M₁) : Real.log z ∈ Icc (-K) K := by
    have hl := Real.log_le_log hM₀ hz.1
    have hu := Real.log_le_log (hM₀.trans_le hz.1) hz.2
    exact ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left ..))).trans hl,
      hu.trans ((le_abs_self _).trans (le_max_right ..))⟩
  have hm := inverse_sqrt_sq_gap_of_log_sq_gap hK (hM₀.trans_le hM.1) (hM₀.trans_le hN.1)
    (bd M hM) (bd N hN) hlog
  have hA : |(Real.sqrt N)⁻¹|≤A := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hM₀) (Real.sqrt_le_sqrt hN.1)
  obtain ⟨hxP,hdP⟩ := hpref hx hy ha hb (ug u hu) (ug v hv) hr hs hab hdv hj hcor
  have hGap := squared_price_diffusion_gap_of_half_holder
    (H := Q*h) (L := P*(1+j)) (Kx := factorFirstPricePrefactor x a (Real.sqrt u) r)
    (Ky := factorFirstPricePrefactor y b (Real.sqrt v) s) (Real.sqrt M)⁻¹ (Real.sqrt N)⁻¹
    hx.1 hy.1 (by positivity) (by positivity) hxP hA hdP (by simpa only [Q,mul_assoc] using hm)
  have hnx : |D.1|≤‖D‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le D
  have hny : |D.2|≤‖D‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le D
  have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hnx 2
  have hsq2 := pow_le_pow_left₀ (abs_nonneg _) hny 2
  rw [sq_abs] at hsq1 hsq2
  have htotal : D.1^2+D.2^2≤2*‖D‖^2 := by linarith only [hsq1,hsq2]
  have hcoef₁ : 0 ≤ C^2*Q := by positivity
  have hcoef₂ : 0 ≤ A^2*P := by positivity
  have hcoef : C^2*(Q*h)+A^2*(P*(1+j))≤(C^2*Q+A^2*P)*(1+h+j) := by
    nlinarith only [hcoef₁,mul_nonneg hcoef₁ hj,mul_nonneg hcoef₂ hh]
  calc
    _ ≤ 2*((2*(C^2*(Q*h)+A^2*(P*(1+j)))*Real.exp R)*|Real.exp x-Real.exp y|) :=
      htotal.trans (mul_le_mul_of_nonneg_left hGap (by norm_num))
    _ = (4*Real.exp R*(C^2*(Q*h)+A^2*(P*(1+j))))*|Real.exp x-Real.exp y| := by ring
    _ ≤ (4*Real.exp R*((C^2*Q+A^2*P)*(1+h+j)))*|Real.exp x-Real.exp y| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by positivity)) (abs_nonneg _)
    _ = _ := by ring

end LSV
