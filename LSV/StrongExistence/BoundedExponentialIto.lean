/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.LocalItoMesh
import LSV.StrongExistence.ContinuousMartingaleExpectedTaylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Identification of the exponential transform on a bounded stop. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4400000

namespace LSV

private theorem abs_exp_cell_le
    {R x y m a : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (ha : 0 ≤ a) (he : y-x = m-a/2) :
    |Real.exp y - Real.exp x - Real.exp x*m - Real.exp x/2*(m^2-a)| ≤
      Real.exp R*(4*(|m|^3+a^3) + a*(|y-x|+|m|)) := by
  let E := Real.exp R
  have hder (z : ℝ) : iteratedDeriv 3 Real.exp z = Real.exp z := by
    simp only [iteratedDeriv_succ,iteratedDeriv_zero,Real.deriv_exp]
  have hT := taylor_quadratic_remainder_bound Real.exp Real.contDiff_exp
    (fun z hz => by rw [hder,abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr hz.2)
    (abs_le.mp hx) (abs_le.mp hy)
  simp only [Real.deriv_exp] at hT
  let q := y-x
  have hq : q = m-a/2 := he
  have hd : (y-x)^2-m^2 = (-a/2)*(y-x+m) := by
    change q^2-m^2 = (-a/2)*(q+m)
    rw [hq]
    ring
  have hb : |(y-x)^2-m^2| ≤ a*(|y-x|+|m|) := by
    rw [hd,abs_mul,abs_div,abs_neg,abs_of_nonneg ha,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (by linarith : a/2 ≤ a) (abs_add_le ..) (abs_nonneg _) ha
  have hlin : |y-x| ≤ |m|+a := by
    rw [he]
    exact (abs_sub _ _).trans (by rw [abs_div,abs_of_nonneg ha,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
  have hc : |y-x|^3 ≤ 4*(|m|^3+a^3) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hlin _).trans ?_
    nlinarith only [mul_nonneg (add_nonneg (abs_nonneg m) ha) (sq_nonneg (|m|-a))]
  have hweight : |Real.exp x/2| ≤ E := by
    rw [abs_of_pos (by positivity)]
    exact (by linarith [Real.exp_pos x] : Real.exp x/2 ≤ Real.exp x).trans
      (Real.exp_le_exp.mpr (abs_le.mp hx).2)
  have hsplit : Real.exp y - Real.exp x - Real.exp x*m - Real.exp x/2*(m^2-a) =
      (Real.exp y - Real.exp x - Real.exp x*(y-x) - Real.exp x/2*(y-x)^2) +
        Real.exp x/2*((y-x)^2-m^2) := by
    have hh : ((y-x)-(m-a/2))*Real.exp x=0 := by rw [he,sub_self,zero_mul]
    linarith only [hh]
  rw [hsplit]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have hT' := hT.trans (mul_le_mul_of_nonneg_right
    (by dsimp [E]; linarith [Real.exp_pos R] : E/6 ≤ E) (pow_nonneg (abs_nonneg _) _))
  have h₁ := hT'.trans (mul_le_mul_of_nonneg_left hc (Real.exp_nonneg R))
  have h₂ := mul_le_mul hweight hb (abs_nonneg _) (Real.exp_nonneg R)
  exact (add_le_add h₁ h₂).trans_eq (by dsimp [E]; ring)

/-- On a bounded stop the exponential increment is identified by its
stochastic sums. The drift is minus one half of the increasing continuous
quadratic clock, with no bound on its time derivative. -/
theorem bounded_exponential_ito_eq_of_compensators
    {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 ≤ T)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X M N : Icc (0 : ℝ) T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hX : StronglyAdapted ℱ X) (hXm : Measurable (fun z : Icc (0 : ℝ) T × Ω => X z.1 z.2))
    (hXc : ∀ᵐ w ∂μ, Continuous (X · w)) (hMc : ∀ᵐ w ∂μ, Continuous (M · w))
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (hN₂ : ∀ t, MemLp (N t) 2 μ)
    (hMa : Martingale (fun t w => (M t w)^2 - ∫ r in Ioc 0 t.val,q r w) ℱ μ)
    (hNa : Martingale (fun t w => (N t w)^2 -
      ∫ r in Ioc 0 t.val,(Real.exp (X (scalarTimeClamp T hT r) w))^2*q r w) ℱ μ)
    (hMN : Martingale (fun t w => M t w*N t w -
      ∫ r in Ioc 0 t.val,Real.exp (X (scalarTimeClamp T hT r) w)*q r w) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 T))))
    (R : ℝ) (hR : 0 ≤ R)
    (hBound : ∀ᵐ w ∂μ, ∀ t, |X t w| ≤ R ∧ |M t w| ≤ R ∧
      |∫ r in Ioc 0 t.val,q r w| ≤ R)
    (hAc : ∀ᵐ w ∂μ, Continuous (fun t : Icc (0 : ℝ) T => ∫ r in Ioc 0 t.val,q r w) ∧
      Monotone (fun t : Icc (0 : ℝ) T => ∫ r in Ioc 0 t.val,q r w))
    (hE : ∀ᵐ w ∂μ, ∀ u v : Icc (0 : ℝ) T, X v w-X u w =
      M v w-M u w-((∫ r in Ioc 0 v.val,q r w) - ∫ r in Ioc 0 u.val,q r w)/2)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ∀ᵐ w ∂μ, Real.exp (X t w)-Real.exp (X s w) = N t w-N s w := by
  let A (t : Icc (0 : ℝ) T) (w : Ω) := ∫ r in Ioc 0 t.val,q r w
  let G (t : Icc (0 : ℝ) T) (w : Ω) := Real.exp (X t w)
  let τ := uniformIntervalSubdivision s t hst
  let Δ := fun (Y : Icc (0 : ℝ) T → Ω → ℝ) n k w => Y (τ n (k+1)) w-Y (τ n k) w
  let e := fun (Y : Icc (0 : ℝ) T → Ω → ℝ) n w => ‖fun k : Fin (n+1) => Δ Y n k w‖
  let err := fun n k w => Δ G n k w - G (τ n k) w*Δ M n k w -
    G (τ n k) w/2*((Δ M n k w)^2-Δ A n k w)
  let Q := fun n w => ∑ k ∈ Finset.range (n+1),G (τ n k) w*((Δ M n k w)^2-Δ A n k w)
  let L := fun n w => N t w-N s w-∑ k ∈ Finset.range (n+1),G (τ n k) w*Δ M n k w
  let D := fun w => G t w-G s w-(N t w-N s w)
  let C := Real.exp R
  have hGa : StronglyAdapted ℱ G := fun u => Real.continuous_exp.comp_stronglyMeasurable (hX u)
  have hGm (u) : Measurable (G u) := ((hGa u).mono (ℱ.le u)).measurable
  have hXm' (u) : Measurable (X u) := ((hX u).mono (ℱ.le u)).measurable
  have hMm (u) : Measurable (M u) := ((hM.stronglyAdapted u).mono (ℱ.le u)).measurable
  have hAa : StronglyAdapted ℱ A := by
    intro u
    convert ((hM.stronglyAdapted u).pow 2).sub (hMa.stronglyAdapted u) using 1
    funext w
    dsimp only [Pi.sub_apply,Pi.pow_apply]
    ring
  have hAm (u) : Measurable (A u) := ((hAa u).mono (ℱ.le u)).measurable
  have hGb : ∀ᵐ w ∂μ, ∀ u, |G u w| ≤ C := hBound.mono (fun w hw u => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hw u).1).2)
  have hM₂ (u) : MemLp (M u) 2 μ :=
    MemLp.of_bound (hMm u).aestronglyMeasurable R
      (hBound.mono (fun _ hw => by simpa only [Real.norm_eq_abs] using (hw u).2.1))
  have hL : Tendsto (fun n => ∫ w,|L n w| ∂μ) atTop (𝓝 0) :=
    scaled_martingale_mesh_error hT μ ℱ M N G q hM hN hM₂ hN₂ hMa hNa hMN hqm hqi hGa
      (Real.continuous_exp.measurable.comp hXm) (hXc.mono (fun _ h => Real.continuous_exp.comp h))
      C hGb s t hst
  have hQ : Tendsto (fun n => ∫ w,|Q n w| ∂μ) atTop (𝓝 0) :=
    weighted_quadratic_mesh_error μ ℱ M A G hM hMa hMc (hAc.mono (fun _ h => h.1)) hGa
      (R+C) (add_nonneg hR (Real.exp_nonneg R))
      ((hAc.and (hBound.and hGb)).mono (fun _ hw => ⟨hw.1.2,fun u =>
        ⟨(hw.2.1 u).2.1.trans (le_add_of_nonneg_right (Real.exp_nonneg R)),
          (hw.2.1 u).2.2.trans (le_add_of_nonneg_right (Real.exp_nonneg R)),
          (hw.2.2 u).trans (le_add_of_nonneg_left hR)⟩⟩)) s t hst
  have hMax (Y : Icc (0 : ℝ) T → Ω → ℝ) (hYm : ∀ u, Measurable (Y u))
      (hYc : ∀ᵐ w ∂μ, Continuous (Y · w)) (hYb : ∀ᵐ w ∂μ, ∀ u, |Y u w| ≤ R) :
      Tendsto (fun n => ∫ w,e Y n w ∂μ) atTop (𝓝 0) ∧
      ∀ n, Integrable (e Y n) μ := by
    refine ⟨continuous_bounded_expected_max_mesh_increment_tendsto μ Y hYm hYc R hR hYb s t hst,?_⟩
    intro n
    have hm : Measurable (e Y n) := (Measurable.of_eval (fun k : Fin (n+1) => (hYm _).sub (hYm _))).norm
    apply (integrable_const (2*R)).mono' hm.aestronglyMeasurable
    filter_upwards [hYb] with w hw
    rw [Real.norm_of_nonneg (show 0 ≤ e Y n w from norm_nonneg _)]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro k
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hw (τ n (k+1)),hw (τ n k)])
  obtain ⟨hx,hxi⟩ := hMax X hXm' hXc (hBound.mono (fun _ h u => (h u).1))
  obtain ⟨hm,hmi⟩ := hMax M hMm hMc (hBound.mono (fun _ h u => (h u).2.1))
  obtain ⟨ha,hai⟩ := hMax A hAm (hAc.mono (fun _ h => h.1)) (hBound.mono (fun _ h u => (h u).2.2))
  have hc := bounded_continuous_martingale_cubic_partitions μ ℱ M hM hMc R hR
    (hBound.mono (fun _ h u => (h u).2.1)) s t hst
  let F := fun n w => C*(4*(∑ k ∈ Finset.range (n+1),|Δ M n k w|^3) +
    8*R*(2*R)*e A n w + 2*R*(e X n w+e M n w))
  have hiCube (n k : ℕ) : Integrable (fun w => |Δ M n k w|^3) μ := by
    apply (integrable_const ((2*R)^3)).mono'
      ((continuous_abs.measurable.comp ((hMm _).sub (hMm _))).pow_const 3).aestronglyMeasurable
    filter_upwards [hBound] with w hw
    change ‖|Δ M n k w|^3‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) _
    linarith [(hw (τ n (k+1))).2.1,(hw (τ n k)).2.1]
  have hf (n) : Integrable (F n) μ :=
    ((((integrable_finsetSum _ (fun k _ => hiCube n k)).const_mul _).add ((hai n).const_mul _)).add
      (((hxi n).add (hmi n)).const_mul _)).const_mul _
  have hF : Tendsto (fun n => ∫ w,F n w ∂μ) atTop (𝓝 0) := by
    have he (n) : (∫ w,F n w ∂μ) =
        C*(4*(∫ w,∑ k ∈ Finset.range (n+1),|Δ M n k w|^3 ∂μ) +
          8*R*(2*R)*(∫ w,e A n w ∂μ) +
          2*R*((∫ w,e X n w ∂μ)+(∫ w,e M n w ∂μ))) := by
      have hsum := integrable_finsetSum (Finset.range (n+1)) (fun k _ => hiCube n k)
      have h₁ := integral_add ((hsum.const_mul (4:ℝ)).add ((hai n).const_mul (8*R*(2*R))))
        (((hxi n).add (hmi n)).const_mul (2*R))
      have h₂ := integral_add (hsum.const_mul (4:ℝ)) ((hai n).const_mul (8*R*(2*R)))
      have h₃ := integral_add (hxi n) (hmi n)
      simp only [Pi.add_apply,integral_const_mul] at h₁ h₂ h₃
      unfold F
      rw [integral_const_mul,h₁,h₂,h₃]
    simp_rw [he]
    simpa only [Δ,τ,mul_zero,add_zero] using
      (((hc.const_mul 4).add (ha.const_mul (8*R*(2*R)))).add ((hx.add hm).const_mul (2*R))).const_mul C
  have hErr (n) : ∀ᵐ w ∂μ, |∑ k ∈ Finset.range (n+1),err n k w| ≤ F n w := by
    filter_upwards [hBound,hAc,hE] with w hw ha' he
    have ht (k : ℕ) : 0 ≤ Δ A n k w := sub_nonneg.mpr (ha'.2
      (uniformIntervalSubdivision_monotone s t hst n (Nat.le_succ k)))
    have hh (Y : Icc (0 : ℝ) T → Ω → ℝ) (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        |Δ Y n k w| ≤ e Y n w := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm
        (fun j : Fin (n+1) => Δ Y n j w) ⟨k,Finset.mem_range.mp hk⟩
    have hcell (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        |err n k w| ≤ C*(4*|Δ M n k w|^3 +
          (8*R*e A n w + (e X n w+e M n w))*Δ A n k w) := by
      have h1 := abs_exp_cell_le (hw (τ n k)).1 (hw (τ n (k+1))).1
        (ht k) (he (τ n k) (τ n (k+1)))
      refine h1.trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg R)
      have hd : Δ A n k w ≤ 2*R := (le_abs_self _).trans ((abs_sub _ _).trans (by
        linarith [(hw (τ n (k+1))).2.2,(hw (τ n k)).2.2]))
      have hs := mul_le_mul ((le_abs_self _).trans (hh A k hk)) hd (ht k) (norm_nonneg _)
      have hd' : (Δ A n k w)^3 ≤ (2*R)*e A n w*Δ A n k w := by
        calc
          _ = (Δ A n k w * Δ A n k w)*Δ A n k w := by ring
          _ ≤ (e A n w*(2*R))*Δ A n k w := mul_le_mul_of_nonneg_right hs (ht k)
          _ = _ := by ring
      have hh' := mul_le_mul_of_nonneg_left (add_le_add (hh X k hk) (hh M k hk)) (ht k)
      linarith only [hd',hh']
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)).trans ?_
    simp only [← Finset.mul_sum,Finset.sum_add_distrib]
    have hsum : (∑ k ∈ Finset.range (n+1),Δ A n k w) ≤ 2*R := by
      rw [Finset.sum_range_sub (fun k => A (τ n k) w)]
      simp only [τ,uniformIntervalSubdivision_end,uniformIntervalSubdivision_zero]
      linarith [le_abs_self (A t w),neg_le_abs (A s w),(hw t).2.2,(hw s).2.2]
    have hc' : 0 ≤ 8*R*e A n w + (e X n w+e M n w) :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR) (norm_nonneg _))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hsum hc')) (Real.exp_nonneg R)).trans_eq ?_
    dsimp [F,C]
    ring
  have hi {Y : Icc (0 : ℝ) T → Ω → ℝ} (hYm : ∀ u, Measurable (Y u)) (B : ℝ)
      (hY : ∀ᵐ w ∂μ, ∀ u, |Y u w| ≤ B) (u : Icc (0 : ℝ) T) : MemLp (Y u) 2 μ :=
    MemLp.of_bound (hYm u).aestronglyMeasurable B
      (hY.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h u))
  have hGi := hi hGm C hGb
  have hAi := hi hAm R (hBound.mono (fun _ h u => (h u).2.2))
  have hiD : Integrable (fun w => |D w|) μ :=
    (((hGi t).sub (hGi s)).sub ((hN₂ t).sub (hN₂ s))).integrable (by norm_num) |>.abs
  have hzero : (∫ w,|D w| ∂μ) = 0 := by
    have hupper (n) : (∫ w,|D w| ∂μ) ≤
        (∫ w,F n w ∂μ) + (∫ w,|Q n w| ∂μ)/2 + (∫ w,|L n w| ∂μ) := by
      have hQi : Integrable (fun w => |Q n w|) μ := by
        apply Integrable.abs
        apply integrable_finsetSum
        intro k _
        exact ((((hM₂ _).sub (hM₂ _)).integrable_sq).sub
          (((hAi _).sub (hAi _)).integrable (by norm_num))).bdd_mul (hGm _).aestronglyMeasurable
            (hGb.mono (fun _ h => by simpa only [Real.norm_eq_abs] using h _))
      have hLi : Integrable (fun w => |L n w|) μ := by
        apply Integrable.abs
        apply (((hN₂ _).sub (hN₂ _)).integrable (by norm_num)).sub
        apply integrable_finsetSum
        intro k _
        exact (hGi _).integrable_mul ((hM₂ _).sub (hM₂ _))
      calc
        _ ≤ ∫ w,F n w + |Q n w|/2 + |L n w| ∂μ := by
          apply integral_mono_ae hiD (((hf n).add (hQi.div_const _)).add hLi)
          filter_upwards [hErr n] with w hw
          have he' : D w = (∑ k ∈ Finset.range (n+1),err n k w) + Q n w/2 - L n w := by
            simp only [err, Q, L,Finset.sum_sub_distrib]
            rw [show (∑ k ∈ Finset.range (n+1),Δ G n k w) = G t w-G s w by
              rw [Finset.sum_range_sub (fun k => G (τ n k) w)]
              simp only [τ,uniformIntervalSubdivision_zero,uniformIntervalSubdivision_end]]
            have hq : (∑ k ∈ Finset.range (n+1),G (τ n k) w/2*((Δ M n k w)^2-Δ A n k w)) =
                (∑ k ∈ Finset.range (n+1),G (τ n k) w*((Δ M n k w)^2-Δ A n k w))/2 := by
              simp only [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro k _
              ring
            rw [hq]
            dsimp only [D]
            ring
          rw [he']
          calc
            _ ≤ |(∑ k ∈ Finset.range (n+1),err n k w) + Q n w/2| + |L n w| := abs_sub _ _
            _ ≤ (|(∑ k ∈ Finset.range (n+1),err n k w)| + |Q n w/2|) + |L n w| :=
              add_le_add (abs_add_le ..) le_rfl
            _ ≤ _ := by
              rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
              exact add_le_add (add_le_add hw le_rfl) le_rfl
        _ = _ := by
          have ha := integral_add ((hf n).add (hQi.div_const (2:ℝ))) hLi
          have hb := integral_add (hf n) (hQi.div_const (2:ℝ))
          simp only [Pi.add_apply,integral_div] at ha hb
          rw [ha,hb]
    refine le_antisymm ?_ (integral_nonneg (fun _ => abs_nonneg _))
    have hh := (hF.add (hQ.div_const 2)).add hL
    simp only [zero_div,add_zero] at hh
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hh hupper
  have heq := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hiD).1 hzero
  exact heq.mono (fun w hw => sub_eq_zero.mp (abs_eq_zero.mp hw))

end LSV
