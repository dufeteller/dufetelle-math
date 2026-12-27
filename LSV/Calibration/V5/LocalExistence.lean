/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.MomentEquation
import LSV.Calibration.V5.ScalarPath
import LSV.Interval.InitialCoupling

/-!
# Local evolution at every finite rank from the V5 data

The construction first chooses a scalar law and then couples it with the
joint initial law by disintegration. Exactly that scalar curve is used for
every family of ambient tests, including linearly dependent families.
-/

open MeasureTheory Set Real
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {ι : Type} [Fintype ι]

abbrev PriceSpace (d : Data) := C(Icc (0:ℝ) d.T,ℝ) × ℝ

theorem Target.coupling (H : Target d) (μ : ProbabilityMeasure (ℝ × ℝ)) :
    ∃ Z : Coupling d μ (PriceSpace d), PriceEquation d.a d.T Z.Q := by
  obtain ⟨ν,h₀,hQ⟩ := H.scalar_path (μ.map Prod.fst)
  let X (s : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) := z (scalarTimeClamp d.T d.T_pos.le s)
  have hm (s : ℝ) : Measurable (X s) := ContinuousMap.measurable_eval _
  have hx : (ν : Measure _).map (X 0) = (μ : Measure (ℝ × ℝ)).fst := by
    change (scalarPathMarginal d.T d.T_pos.le ν 0 : Measure ℝ) = _
    rw [h₀,ProbabilityMeasure.toMeasure_map]
    rfl
  obtain ⟨nuPair,hnuPair,hfst,hmap⟩ := Interval.couple_initial μ (ν : Measure _) (X 0) (hm 0) hx
  let Z : Coupling d μ (PriceSpace d) := {
    ν := ⟨nuPair,hnuPair⟩
    w := fun p => (X 0 p.1,p.2)
    mw := ((hm 0).comp measurable_fst).prodMk measurable_snd
    joint := hmap
    X := fun s p => X s p.1
    Q := scalarPathMarginal d.T d.T_pos.le ν
    borel := by
      apply Continuous.measurable
      simp only [X]
      fun_prop
    continuous := fun p => p.1.continuous.comp (scalarTimeClamp d.T d.T_pos.le).continuous
    initial := ae_of_all _ fun _ => rfl
    price := by
      intro s
      change nuPair.map (X s ∘ Prod.fst) = (ν : Measure _).map (X s)
      rw [← Measure.map_map (hm s) measurable_fst,hfst] }
  exact ⟨Z,hQ⟩

def finiteStage (P : Potential d) (φ : ι → smoothCompactTests)
    (L : ℝ) (hL : (P.rate + 4*P.alpha)*d.T^2 ≤ L) : Stage P ι where
  test := fun i => boundedTest (φ i)
  t := d.T
  ht := ⟨d.T_pos,le_rfl⟩
  L := L
  positive := by
    have := P.rate_pos
    have := P.alpha_pos
    have := d.T_pos
    exact lt_of_lt_of_le (by positivity) hL
  large := le_trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) P.alpha_pos.le)) (sq_nonneg _)) hL

/-- Equations (37), (39), (40) and the upper entry bound (41), from
(H), (L), (C) and the given initial measure. The terminal date b may
depend on the rank. No scalar path or score is an input. -/
theorem finite_rank_local (H : Target d) (B : Bounds P D) (hμ : P.Initial μ) :
    ∃ Z : Coupling d μ (PriceSpace d), PriceEquation d.a d.T Z.Q ∧
    ∀ (ι : Type) [Fintype ι] (φ : ι → smoothCompactTests) (L : ℝ)
      (hL : (P.rate + 4*P.alpha)*d.T^2 ≤ L) (ε : ℝ), 0 < ε →
      let A := finiteStage P φ L hL
      ∃ (J : A.Projection Z ε) (m : ℝ → ι → ℝ) (b : ℝ),
        b ∈ Ioc 0 d.T ∧ Continuous m ∧ m 0 = A.initial μ ∧ J.Solves φ m b ∧
        ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
          ∀ t : Ioc (0:ℝ) d.T, t.val ≤ η →
          J.energy m t ≤ L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ := by
  obtain ⟨Z,hZ⟩ := H.coupling μ
  refine ⟨Z,hZ,?_⟩
  intro κ _ φ L hL ε hε A
  obtain ⟨J⟩ := A.projection Z hL hε
  exact ⟨J,J.local_solution φ hL hε B H hμ⟩

end
end LSV.Calibration.V5
