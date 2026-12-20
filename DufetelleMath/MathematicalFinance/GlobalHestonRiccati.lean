import DufetelleMath.MathematicalFinance.HestonProjectiveNoPole
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Operator.Mul

/-! Global Heston Riccati evolution from the exponential of its projective linear system. -/

open Complex Set

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

/-- The projective linear system has a nonvanishing pair for every real
time, obtained from the exponential of a bounded linear operator. -/
theorem exists_projectiveLinearPair (p q r z₀ : ℂ) :
    ∃ n d : ℝ → ℂ, Continuous n ∧ Continuous d ∧ n 0 = z₀ ∧ d 0 = 1 ∧
      (∀ t, HasDerivAt n ((q/2)*n t+r*d t) t) ∧
      (∀ t, HasDerivAt d (-p*n t-(q/2)*d t) t) ∧ ∀ t, n t ≠ 0 ∨ d t ≠ 0 := by
  let E := ℂ × ℂ
  let X := E →L[ℝ] E
  let l := ContinuousLinearMap.fst ℝ ℂ ℂ
  let m := ContinuousLinearMap.snd ℝ ℂ ℂ
  let mul := ContinuousLinearMap.mul ℝ ℂ
  let A : X := (((mul (q/2)).comp l)+((mul r).comp m)).prod
    (((mul (-p)).comp l)-((mul (q/2)).comp m))
  let init : E := (z₀,1)
  let ex (t : ℝ) : X := NormedSpace.exp (t • A)
  let y (t : ℝ) : E := ex t init
  let n (t : ℝ) := (y t).1
  let d (t : ℝ) := (y t).2
  have hyDer (t : ℝ) : HasDerivAt y (A (y t)) t := by
    have h := (ContinuousLinearMap.apply ℝ E init).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
    exact h
  have hyCont : Continuous y := continuous_iff_continuousAt.mpr fun t => (hyDer t).continuousAt
  have hy₀ : y 0 = init := by
    have h₀ : (0 : ℝ) • A = (0 : X) := zero_smul ℝ A
    exact (congrArg (fun L : X => NormedSpace.exp L init) h₀).trans
      ((congrArg (fun L : X => L init) (NormedSpace.exp_zero (𝔸 := X))).trans
        (ContinuousLinearMap.one_apply init))
  have hDerN (t : ℝ) : HasDerivAt n ((q/2)*n t+r*d t) t :=
    l.hasFDerivAt.comp_hasDerivAt t (hyDer t)
  have hDerD (t : ℝ) : HasDerivAt d (-p*n t-(q/2)*d t) t :=
    m.hasFDerivAt.comp_hasDerivAt t (hyDer t)
  refine ⟨n,d,hyCont.fst,hyCont.snd,congrArg Prod.fst hy₀,congrArg Prod.snd hy₀,hDerN,hDerD,fun t => ?_⟩
  have hcomm : Commute (-(t • A)) (t • A) := (Commute.refl (t • A)).neg_left
  have hBall (L : X) : L ∈ Metric.eball (0 : X) (NormedSpace.expSeries ℝ X).radius := by
    change edist L 0 < _
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hInv : ex (-t)*ex t = 1 := by
    calc
      _ = NormedSpace.exp (-(t • A))*NormedSpace.exp (t • A) :=
        congrArg (fun L : X => NormedSpace.exp L*NormedSpace.exp (t • A)) (neg_smul t A)
      _ = NormedSpace.exp (-(t • A)+(t • A)) :=
        (NormedSpace.exp_add_of_commute_of_mem_ball hcomm (hBall _) (hBall _)).symm
      _ = _ := by rw [neg_add_cancel,NormedSpace.exp_zero]
  have hApply : ex (-t) (y t) = init := congrArg (fun L : X => L init) hInv
  by_cases hn : n t = 0
  · right
    intro hd
    have hy : y t = 0 := Prod.ext hn hd
    have hBad : (0 : E) = init := (map_zero (ex (-t))).symm.trans
      ((congrArg (fun v : E => ex (-t) v) hy).symm.trans hApply)
    exact zero_ne_one (congrArg Prod.snd hBad)
  · exact Or.inl hn

/-- For nonnegative mean reversion and admissible correlation, every
initial point of the left half-plane admits a Heston Riccati coefficient
on every finite horizon. The same real-time path works for all horizons. -/
theorem exists_global_hestonRiccati {κ ξ ρ a u : ℝ} (hκ : 0 ≤ κ) (hρ : |ρ| ≤ 1) (z₀ : ℂ) (h₀ : z₀.re ≤ 0) :
    ∃ z : ℝ → ℂ, z 0 = z₀ ∧ ContinuousOn z (Ici 0) ∧
      (∀ t ≥ 0, HasDerivAt z (hestonCharacteristicRiccati κ ξ ρ a u (z t)) t) ∧
      ∀ t ≥ 0, (z t).re ≤ 0 ∧ Complex.normSq (z t) ≤ Real.exp t*Complex.normSq z₀+
        (Real.exp t-1)*Complex.normSq (hestonCharacteristicRiccati κ ξ ρ a u 0) := by
  let p : ℂ := ξ^2/2
  let q : ℂ := (ρ:ℂ)*ξ*a*(I*u)-κ
  let r : ℂ := (a:ℂ)^2*((I*u)^2-I*u)/2
  obtain ⟨n,d,hnc,hdc,hn₀,hd₀,hn,hd,hPair⟩ := exists_projectiveLinearPair p q r z₀
  let z (t : ℝ) := n t/d t
  have hz₀ : z 0 = z₀ := by
    change n 0/d 0 = z₀
    rw [hn₀,hd₀,div_one]
  have hDen (T : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) : d t ≠ 0 := by
    have hInit : (n 0/d 0).re ≤ 0 := (congrArg Complex.re hz₀).trans_le h₀
    apply hestonProjective_denominator_ne_zero (T := T) hnc hdc (hd₀.trans_ne one_ne_zero) hκ hρ hInit
      (fun s _ => hPair s) (fun s _ => hn s) (fun s _ => hd s) t ht
  have hzDer (t : ℝ) (ht : 0 ≤ t) : HasDerivAt z (hestonCharacteristicRiccati κ ξ ρ a u (z t)) t :=
    hasDerivAt_hestonProjectiveRiccati (hDen t t ⟨ht,le_rfl⟩) (hn t) (hd t)
  refine ⟨z,hz₀,fun t ht => (hzDer t ht).continuousAt.continuousWithinAt,hzDer,fun t ht => ?_⟩
  obtain ⟨Z,hZc,hNear⟩ := DufetelleMath.Analysis.exists_continuous_projectivePath_near_Icc ht hnc hdc (hDen t)
  have hVal (v : ℝ) (hv : v ∈ Icc 0 t) : Z v = z v := (hNear v hv).eq_of_nhds
  have hZDer (v : ℝ) (hv : v ∈ Icc 0 t) : HasDerivAt Z (hestonCharacteristicRiccati κ ξ ρ a u (Z v)) v :=
    (hVal v hv).symm ▸ ((hzDer v hv.1).congr_of_eventuallyEq (hNear v hv))
  have hZ₀ : Z 0 = z₀ := (hVal 0 ⟨le_rfl,ht⟩).trans hz₀
  have hRe0 : (Z 0).re ≤ 0 := (congrArg Complex.re hZ₀).trans_le h₀
  have hRe := hestonCharacteristicRiccati_re_nonpos hZc hρ hRe0 hZDer t ⟨ht,le_rfl⟩
  have hSq := hestonCharacteristicRiccati_normSq_le hZc hκ hρ hRe0 hZDer t ⟨ht,le_rfl⟩
  rw [hVal t ⟨ht,le_rfl⟩] at hRe hSq
  rw [hZ₀] at hSq
  exact ⟨hRe,hSq⟩

end DufetelleMath.MathematicalFinance
