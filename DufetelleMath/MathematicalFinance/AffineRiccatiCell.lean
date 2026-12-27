/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.HestonAffineCharacteristic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The projective affine step with a terminal variance load. -/

open Set Filter
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

def affineCellNumerator (q p m ell v : ℂ) : ℂ := (1+m+q*ell)*v+p*ell

def affineCellDenominator (q χ m ell v : ℂ) : ℂ := 1+m-(q+χ*v)*ell

noncomputable def affineCellLoad (q p χ m ell v : ℂ) : ℂ :=
  affineCellNumerator q p m ell v/affineCellDenominator q χ m ell v

/-- The determinant is exactly four times the damping factor for a
cell with `delta² = q² - chi*p` and `delta*ell = 1-m`. -/
theorem affineCellDeterminant_eq {q p χ δ m ell : ℂ}
    (hδ : δ^2 = q^2-χ*p) (hEll : δ*ell = 1-m) (v : ℂ) :
    (1+m+q*ell)*affineCellDenominator q χ m ell v+
      χ*ell*affineCellNumerator q p m ell v = 4*m := by
  have hSq : δ^2*ell^2 = (1-m)^2 := by rw [← mul_pow,hEll]
  calc
    _ = (1+m)^2-(q^2-χ*p)*ell^2 := by unfold affineCellDenominator affineCellNumerator; ring
    _ = (1+m)^2-(1-m)^2 := by rw [← hδ,hSq]
    _ = _ := by ring

private theorem hasDerivAt_affineCellDenominator_load (q χ m ell v : ℂ) :
    HasDerivAt (affineCellDenominator q χ m ell) (-(χ*ell)) v := by
  have hId : HasDerivAt (fun z : ℂ => z) 1 v := hasDerivAt_id _
  convert (((hId.const_mul χ).const_add q).mul_const ell).const_sub (1+m) using 1
  · rfl
  · ring

/-- The derivative with respect to the incoming load is the determinant
divided by the square of the cell denominator. -/
theorem hasDerivAt_affineCellLoad_terminal {q p χ δ m ell v : ℂ}
    (hδ : δ^2 = q^2-χ*p) (hEll : δ*ell = 1-m) (hD : affineCellDenominator q χ m ell v ≠ 0) :
    HasDerivAt (affineCellLoad q p χ m ell) (4*m/(affineCellDenominator q χ m ell v)^2) v := by
  have hId : HasDerivAt (fun z : ℂ => z) 1 v := hasDerivAt_id _
  have hN : HasDerivAt (affineCellNumerator q p m ell) (1+m+q*ell) v := by
    convert (hId.const_mul (1+m+q*ell)).add_const (p*ell) using 1
    · rfl
    · simp
  convert hN.div (hasDerivAt_affineCellDenominator_load q χ m ell v) hD using 1
  · rfl
  · rw [mul_neg,sub_neg_eq_add,mul_comm (affineCellNumerator q p m ell v),
      affineCellDeterminant_eq hδ hEll]

/-- The derivative of the logarithmic immigration term at a terminal
load where the principal branch is analytic. -/
theorem hasDerivAt_affineCellImmigration_terminal (q χ m ell ν v : ℂ)
    (hBranch : affineCellDenominator q χ m ell v/2 ∈ Complex.slitPlane) :
    HasDerivAt (fun z => -ν*Complex.log (affineCellDenominator q χ m ell z/2))
      (ν*χ*ell/affineCellDenominator q χ m ell v) v := by
  have hD : affineCellDenominator q χ m ell v ≠ 0 := by
    intro hZero
    exact Complex.slitPlane_ne_zero hBranch (by rw [hZero,zero_div])
  have h := ((Complex.hasDerivAt_log hBranch).comp v
    ((hasDerivAt_affineCellDenominator_load q χ m ell v).div_const 2)).const_mul (-ν)
  convert h using 1
  · rfl
  · rw [inv_div]
    field_simp [hD]

/-- The difference of two loads factors through the projective
determinant. This form preserves first-order differences in the
high-frequency interval propagation. -/
theorem affineCellLoad_sub {q p χ δ m ell v w : ℂ}
    (hδ : δ^2 = q^2-χ*p) (hEll : δ*ell = 1-m)
    (hv : affineCellDenominator q χ m ell v ≠ 0)
    (hw : affineCellDenominator q χ m ell w ≠ 0) :
    affineCellLoad q p χ m ell v-affineCellLoad q p χ m ell w =
      4*m*(v-w)/(affineCellDenominator q χ m ell v*affineCellDenominator q χ m ell w) := by
  let N := affineCellNumerator q p m ell
  let Q := affineCellDenominator q χ m ell
  change N v/Q v-N w/Q w = 4*m*(v-w)/(Q v*Q w)
  have hN : N v = N w+(1+m+q*ell)*(v-w) := by
    dsimp only [N,affineCellNumerator]
    ring
  have hQ : Q v = Q w-χ*ell*(v-w) := by
    dsimp only [Q,affineCellDenominator]
    ring
  change Q v ≠ 0 at hv
  change Q w ≠ 0 at hw
  rw [div_sub_div _ _ hv hw]
  congr 1
  rw [hN,hQ]
  have hDet := affineCellDeterminant_eq hδ hEll w
  change (1+m+q*ell)*Q w+χ*ell*N w = 4*m at hDet
  linear_combination (v-w)*hDet

/-- Homogeneous coordinates compute the outgoing load by one matrix
multiplication, without division between cells. -/
theorem affineCellLoad_homogeneous {q p χ m ell n d : ℂ} (hd : d ≠ 0) :
    affineCellLoad q p χ m ell (n/d) =
      ((1+m+q*ell)*n+p*ell*d)/((1+m-q*ell)*d-χ*ell*n) := by
  have hNum : affineCellNumerator q p m ell (n/d)*d = (1+m+q*ell)*n+p*ell*d := by
    unfold affineCellNumerator
    field_simp [hd]
  have hDen : affineCellDenominator q χ m ell (n/d)*d =
      (1+m-q*ell)*d-χ*ell*n := by
    unfold affineCellDenominator
    field_simp [hd]
    ring
  rw [← hNum,← hDen,mul_div_mul_right _ _ hd]
  rfl

/-- Subtracting the terminal-zero load gives the exact marked
homography used in the moment calculation of §49.1. -/
theorem affineCellLoad_terminal_sub_zero {q p χ δ m ell v : ℂ}
    (hδ : δ^2 = q^2-χ*p) (hEll : δ*ell = 1-m)
    (hD₀ : affineCellDenominator q χ m ell 0 ≠ 0)
    (hD : affineCellDenominator q χ m ell v ≠ 0) :
    let d₀ := affineCellDenominator q χ m ell 0
    affineCellLoad q p χ m ell v-affineCellLoad q p χ m ell 0 =
      (4*m/d₀^2)*v/(1-(χ*ell/d₀)*v) := by
  dsimp only
  let d₀ := affineCellDenominator q χ m ell 0
  let k := 1-(χ*ell/d₀)*v
  have hd₀ : d₀ ≠ 0 := hD₀
  have hLinear : affineCellDenominator q χ m ell v = d₀-χ*v*ell := by
    dsimp only [d₀,affineCellDenominator]
    ring
  have hDecomp : affineCellDenominator q χ m ell v = d₀*k := by
    rw [hLinear]
    dsimp only [k]
    field_simp [hd₀]
  have hNear : k ≠ 0 := by
    intro hZero
    exact hD (hDecomp.trans (by rw [hZero,mul_zero]))
  change affineCellNumerator q p m ell v/affineCellDenominator q χ m ell v-
    affineCellNumerator q p m ell 0/d₀ = (4*m/d₀^2)*v/k
  have hNum : affineCellNumerator q p m ell v =
      affineCellNumerator q p m ell 0+(1+m+q*ell)*v := by
    unfold affineCellNumerator
    ring
  have hCancel : d₀*(1-k) = χ*ell*v := by
    dsimp only [k]
    field_simp [hd₀]
    ring
  rw [hDecomp,hNum]
  field_simp [hd₀,hNear]
  have hDet := affineCellDeterminant_eq hδ hEll 0
  change (1+m+q*ell)*d₀+χ*ell*affineCellNumerator q p m ell 0 = 4*m at hDet
  linear_combination v*hDet+affineCellNumerator q p m ell 0*hCancel

/-- The denominator used for the high-frequency expansion agrees with
the low-frequency cell denominator. The two Riccati roots are
distinct and the incoming load lies away from the upper root. -/
theorem affineCellDenominator_eq_root_fraction {q χ δ m ell v : ℂ}
    (hχ : χ ≠ 0) (hδ₀ : δ ≠ 0) (hEll : δ*ell = 1-m)
    (hv : v-(-q+δ)/χ ≠ 0) :
    let aMinus := (-q-δ)/χ
    let aPlus := (-q+δ)/χ
    let g := (v-aMinus)/(v-aPlus)
    affineCellDenominator q χ m ell v/2 = (1-g*m)/(1-g) := by
  intro aMinus aPlus g
  have hRoots : aMinus-aPlus = -(2*δ)/χ := by dsimp only [aMinus,aPlus]; ring
  have hDiff : aMinus-aPlus ≠ 0 := by
    rw [hRoots]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hδ₀)) hχ
  have hvA : v-aPlus ≠ 0 := hv
  have hG : (1-g)*(v-aPlus) = aMinus-aPlus := by
    dsimp only [g]
    field_simp [hvA]
    ring
  have hG₀ : 1-g ≠ 0 := by
    intro hz
    exact hDiff (hG.symm.trans (by rw [hz,zero_mul]))
  have hNumerator : (1-g*m)*(v-aPlus) = v-aPlus-m*(v-aMinus) := by
    dsimp only [g]
    field_simp [hvA]
  conv_rhs => rw [← mul_div_mul_right (1-g*m) (1-g) hvA,hG,hNumerator,hRoots]
  have hEll' : ell = (1-m)/δ := eq_div_of_mul_eq hδ₀ (by rw [mul_comm,hEll])
  unfold affineCellDenominator aMinus aPlus
  rw [hEll']
  field_simp [hχ,hδ₀]
  ring

/-- The stable root-ratio form gives the same outgoing load
as the low-frequency projective step. -/
theorem affineCellLoad_eq_root_fraction {q p χ δ m ell v : ℂ}
    (hχ : χ ≠ 0) (hδ₀ : δ ≠ 0) (hδ : δ^2 = q^2-χ*p) (hEll : δ*ell = 1-m)
    (hv : v-(-q+δ)/χ ≠ 0) (hD : affineCellDenominator q χ m ell v ≠ 0) :
    let aMinus := (-q-δ)/χ
    let aPlus := (-q+δ)/χ
    let g := (v-aMinus)/(v-aPlus)
    affineCellLoad q p χ m ell v = (aMinus-g*m*aPlus)/(1-g*m) := by
  intro aMinus aPlus g
  have hvA : v-aPlus ≠ 0 := hv
  have hRoots : aMinus-aPlus = -(2*δ)/χ := by dsimp only [aMinus,aPlus]; ring
  have hG : (1-g)*(v-aPlus) = aMinus-aPlus := by
    dsimp only [g]
    field_simp [hvA]
    ring
  have hG₀ : 1-g ≠ 0 := by
    intro hz
    rw [hz,zero_mul,hRoots] at hG
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hδ₀)) hχ hG.symm
  have hStableD : affineCellDenominator q χ m ell v/2 = (1-g*m)/(1-g) :=
    affineCellDenominator_eq_root_fraction hχ hδ₀ hEll hv
  have hGm : 1-g*m ≠ 0 := by
    intro hz
    rw [hz,zero_div] at hStableD
    exact (div_ne_zero hD (by norm_num)) hStableD
  have hEll' : ell = (1-m)/δ := eq_div_of_mul_eq hδ₀ (by rw [mul_comm,hEll])
  have hStableN : affineCellNumerator q p m ell v/2*(1-g) = aMinus-g*m*aPlus := by
    apply mul_right_cancel₀ hvA
    rw [mul_assoc,hG,hRoots,sub_mul]
    have hSimpl : g*m*aPlus*(v-aPlus) = m*aPlus*(v-aMinus) := by
      dsimp only [g]
      field_simp [hvA]
    rw [hSimpl,hEll']
    dsimp only [aMinus,aPlus,affineCellNumerator]
    field_simp [hχ,hδ₀]
    linear_combination (m-1)*hδ
  apply (div_eq_div_iff hD hGm).mpr
  rw [← hStableN,← (eq_div_iff hG₀).mp hStableD]
  ring

/-- The marked affine factor has the terminal-zero transform times
the single logarithmic correction and the shifted load. The angle
hypothesis specifies the branch for the pair of logarithms. -/
theorem affineCell_terminal_exponential_factor {q p χ δ m ell v ν y A : ℂ}
    (hδ : δ^2 = q^2-χ*p) (hEll : δ*ell = 1-m)
    (hD₀ : affineCellDenominator q χ m ell 0 ≠ 0)
    (hD : affineCellDenominator q χ m ell v ≠ 0)
    (hArg : (affineCellDenominator q χ m ell 0/2).arg+
      (1-(χ*ell/affineCellDenominator q χ m ell 0)*v).arg ∈ Ioc (-Real.pi) Real.pi) :
    let d₀ := affineCellDenominator q χ m ell 0
    let α := 4*m/d₀^2
    let β := χ*ell/d₀
    Complex.exp (A-ν*Complex.log (affineCellDenominator q χ m ell v/2)+
      y*affineCellLoad q p χ m ell v) =
      Complex.exp (A-ν*Complex.log (d₀/2)+y*affineCellLoad q p χ m ell 0)*
        Complex.exp (-ν*Complex.log (1-β*v)+y*(α*v/(1-β*v))) := by
  intro d₀ α β
  have hd : d₀ ≠ 0 := hD₀
  have hDval : affineCellDenominator q χ m ell v = d₀*(1-β*v) := by
    have hLin : affineCellDenominator q χ m ell v = d₀-χ*ell*v := by
      dsimp only [d₀,affineCellDenominator]
      ring
    rw [hLin]
    dsimp only [β]
    field_simp [hd]
  have hBeta : 1-β*v ≠ 0 := by
    intro hZ
    exact hD (hDval.trans (by rw [hZ,mul_zero]))
  have hLog : Complex.log (affineCellDenominator q χ m ell v/2) =
      Complex.log (d₀/2)+Complex.log (1-β*v) := by
    rw [hDval,show d₀*(1-β*v)/2 = (d₀/2)*(1-β*v) by ring,
      Complex.log_mul (div_ne_zero hd (by norm_num)) hBeta hArg]
  have hLoad := affineCellLoad_terminal_sub_zero hδ hEll hD₀ hD
  change affineCellLoad q p χ m ell v-affineCellLoad q p χ m ell 0 = α*v/(1-β*v) at hLoad
  rw [← Complex.exp_add,hLog]
  congr 1
  linear_combination y*hLoad

private theorem affineCell_time_derivatives {q p χ δ v h : ℂ}
    (hδ₀ : δ ≠ 0) (hδ : δ^2 = q^2-χ*p) :
    let m := fun z : ℂ => Complex.exp (-δ*z)
    let ell := fun z : ℂ => (1-m z)/δ
    let n := fun z => affineCellNumerator q p (m z) (ell z) v
    let d := fun z => affineCellDenominator q χ (m z) (ell z) v
    HasDerivAt n ((q-δ)/2*n h+p/2*d h) h ∧
      HasDerivAt d (-(χ/2)*n h-(q+δ)/2*d h) h := by
  intro m ell n d
  have hm : HasDerivAt m (-δ*m h) h := by
    have hId : HasDerivAt (fun z : ℂ => z) 1 h := hasDerivAt_id _
    convert (hId.const_mul (-δ)).cexp using 1
    simp only [m]
    ring
  have hEllD : HasDerivAt ell (m h) h := by
    convert (hm.const_sub 1).div_const δ using 1
    field_simp [hδ₀]
  have hRel : m h = 1-δ*ell h := by
    dsimp only [ell]
    field_simp [hδ₀]
    ring
  constructor
  · convert (((hm.const_add 1).add (hEllD.const_mul q)).mul_const v).add (hEllD.const_mul p)
      using 1
    · rfl
    · change (q-δ)/2*((1+m h+q*ell h)*v+p*ell h) +
      p/2*(1+m h-(q+χ*v)*ell h) = (-δ*m h+q*m h)*v+p*m h
      rw [hRel]
      linear_combination -(ell h*v)/2*hδ
  · convert (hm.const_add 1).sub (hEllD.const_mul (q+χ*v)) using 1
    · rfl
    · change -(χ/2)*((1+m h+q*ell h)*v+p*ell h) -
      (q+δ)/2*(1+m h-(q+χ*v)*ell h) = -δ*m h-(q+χ*v)*m h
      rw [hRel]
      linear_combination -(ell h)/2*hδ

/-- The time-dependent cell solves the Riccati equation and its
immigration equation on each analytic branch of the denominator. -/
theorem hasDerivAt_affineCell_time {q p χ δ ν v h : ℂ}
    (hδ₀ : δ ≠ 0) (hδ : δ^2 = q^2-χ*p) :
    let m := fun z : ℂ => Complex.exp (-δ*z)
    let ell := fun z : ℂ => (1-m z)/δ
    let d := fun z => affineCellDenominator q χ (m z) (ell z) v
    let V := fun z => affineCellLoad q p χ (m z) (ell z) v
    let A := fun z => -ν*((q+δ)*z/2+Complex.log (d z/2))
    d h/2 ∈ Complex.slitPlane →
    HasDerivAt V (χ/2*(V h)^2+q*V h+p/2) h ∧ HasDerivAt A (ν*χ/2*V h) h := by
  intro m ell d V A hBranch
  let n := fun z => affineCellNumerator q p (m z) (ell z) v
  have hD : d h ≠ 0 := by
    intro hZero
    exact Complex.slitPlane_ne_zero hBranch (by rw [hZero,zero_div])
  obtain ⟨hn,hd⟩ := affineCell_time_derivatives (v := v) (h := h) hδ₀ hδ
  change HasDerivAt n ((q-δ)/2*n h+p/2*d h) h at hn
  change HasDerivAt d (-(χ/2)*n h-(q+δ)/2*d h) h at hd
  constructor
  · convert hn.div hd hD using 1
    · rfl
    · change χ/2*(n h/d h)^2+q*(n h/d h)+p/2 =
      (((q-δ)/2*n h+p/2*d h)*d h-n h*(-(χ/2)*n h-(q+δ)/2*d h))/(d h)^2
      field_simp [hD]
      ring
  · have hId : HasDerivAt (fun z : ℂ => z) 1 h := hasDerivAt_id _
    have hRate := ((hId.const_mul (q+δ)).div_const 2)
    have hLog := (Complex.hasDerivAt_log hBranch).comp h (hd.div_const 2)
    convert (hRate.add hLog).const_mul (-ν) using 1
    · rfl
    · change ν*χ/2*(n h/d h) =
      -ν*((q+δ)*1/2+(d h/2)⁻¹*((-(χ/2)*n h-(q+δ)/2*d h)/2))
      rw [inv_div]
      field_simp [hD]
      ring

/-- At elapsed time zero the marked affine cell preserves its
incoming load and has zero logarithmic amplitude increment. -/
theorem affineCell_time_zero (q p χ δ ν v : ℂ) :
    affineCellLoad q p χ (Complex.exp (-δ*0)) ((1-Complex.exp (-δ*0))/δ) v = v ∧
      -ν*((q+δ)*0/2+Complex.log
        (affineCellDenominator q χ (Complex.exp (-δ*0)) ((1-Complex.exp (-δ*0))/δ) v/2)) = 0 := by
  simp [affineCellLoad,affineCellNumerator,affineCellDenominator]

/-- The load and logarithmic immigration term of one affine cell. -/
structure AffineTerminalCell where
  load : ℂ → ℂ
  immigration : ℂ → ℂ

/-- Propagate the terminal load backward through the supplied cells,
listed from the last time cell to the first. -/
def affineTerminalLog (initialVariance : ℂ) : List AffineTerminalCell → ℂ → ℂ
  | [], terminal => initialVariance*terminal
  | cell::rest, terminal => cell.immigration terminal+
      affineTerminalLog initialVariance rest (cell.load terminal)

/-- The logarithmic derivative makes one reverse sweep on the recorded
loads, starting with the initial variance. -/
noncomputable def affineTerminalAdjoint (initialVariance : ℂ) : List AffineTerminalCell → ℂ → ℂ
  | [], _ => initialVariance
  | cell::rest, terminal => deriv cell.immigration terminal+
      affineTerminalAdjoint initialVariance rest (cell.load terminal)*deriv cell.load terminal

/-- Only the visited points need valid derivative branches. -/
def affineTerminalPathDifferentiable : List AffineTerminalCell → ℂ → Prop
  | [], _ => True
  | cell::rest, terminal =>
      DifferentiableAt ℂ cell.immigration terminal ∧ DifferentiableAt ℂ cell.load terminal ∧
        affineTerminalPathDifferentiable rest (cell.load terminal)

/-- The sweep is the exact derivative of the accumulated logarithm.
At a visited cell its update is `A_v + lambda * V_v`. -/
theorem hasDerivAt_affineTerminalLog (initialVariance : ℂ)
    (cells : List AffineTerminalCell) (terminal : ℂ)
    (h : affineTerminalPathDifferentiable cells terminal) :
    HasDerivAt (affineTerminalLog initialVariance cells)
      (affineTerminalAdjoint initialVariance cells terminal) terminal := by
  induction cells generalizing terminal with
  | nil =>
    simpa only [affineTerminalLog,affineTerminalAdjoint,mul_one,id_eq] using
      ((hasDerivAt_id terminal).const_mul initialVariance)
  | cons cell cells ih =>
    obtain ⟨hA,hV,hRest⟩ := h
    have hInner := (ih (cell.load terminal) hRest).comp terminal hV.hasDerivAt
    exact hA.hasDerivAt.add hInner

/-- A parameter used in one cell contributes the sum of its immigration
derivative and its load derivative multiplied by the preceding sweep. -/
theorem hasDerivAt_affineTerminalTransform_parameter
    (initialVariance suffix : ℂ) (cells : List AffineTerminalCell)
    {parameter A' V' : ℂ} {A V : ℂ → ℂ}
    (hA : HasDerivAt A A' parameter) (hV : HasDerivAt V V' parameter)
    (hBranch : affineTerminalPathDifferentiable cells (V parameter)) :
    HasDerivAt (fun u => Complex.exp (suffix+A u+affineTerminalLog initialVariance cells (V u)))
      (Complex.exp (suffix+A parameter+affineTerminalLog initialVariance cells (V parameter))*
        (A'+affineTerminalAdjoint initialVariance cells (V parameter)*V')) parameter := by
  exact ((hA.const_add suffix).add
    ((hasDerivAt_affineTerminalLog initialVariance cells _ hBranch).comp parameter hV)).cexp

end DufetelleMath.MathematicalFinance
