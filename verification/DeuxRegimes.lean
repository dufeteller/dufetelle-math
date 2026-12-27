/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries

/-!
# Heston–LSV à deux régimes

La volatilité de la variance passe de 1 à 2, la vitesse de rappel de
1 à 4. Le rapport simultané reste 2, alors que le calcul à partir des
extrema séparés donnerait seulement 1/2.
-/

open LSV.Interval LSV.Interval.Corollaries MeasureTheory Set
set_option autoImplicit false
namespace DeuxRegimes
noncomputable section

def palier (b t : ℝ) : ℝ := if t ≤ 1/2 then 1 else b

theorem mesurable (b : ℝ) : Measurable (palier b) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

def parametres : HestonData where
  T := 1
  Tpos := one_pos
  a := fun _ => 1
  κ := palier 4
  θ := fun _ => 1
  ξ := palier 2
  ρ := fun _ => -1/2
  ma := measurable_const
  mκ := mesurable 4
  mt := measurable_const
  mx := mesurable 2
  mr := measurable_const
  K := 4
  c := 1
  Kpos := by norm_num
  cpos := one_pos
  rhoStar := 1/2
  rho_lt := by norm_num
  kappa := by intro t _; unfold palier; split <;> norm_num
  theta := by intro t _; norm_num
  xi := by intro t _; unfold palier; split <;> norm_num
  rho := by intro t _; norm_num

theorem indice : parametres.index = 2 := by
  apply HestonData.index_of_constant_ratio
  intro t _
  change 2*palier 4 t * 1 / (palier 2 t)^2 = 2
  unfold palier
  split <;> norm_num

def cible : Target parametres.model where
  amin := 1
  amax := 1
  K := 1
  amin_pos := one_pos
  bounds := fun _ _ _ => ⟨le_rfl, le_rfl⟩
  ax := fun _ => 0
  axx := fun _ => 0
  mx := measurable_const
  mxx := measurable_const
  sections := ae_of_all _ fun _ =>
    ⟨continuous_const,sec_const univ 1,sec_const univ 0,ae_of_all _ fun _ => by norm_num⟩

/-- Pour tout départ ponctuel admissible, une seule solution suffit
à toute la plage 1 < r < 4/3. -/
theorem existence (x y : ℝ) (hy : 0 < y) : Nonempty (Solution cible (pointLaw x y) (4/3)) := by
  have h := heston_calibrated_weak_existence parametres cible
    (by rw [indice]; norm_num) _ (PositiveInitial.point _ x hy)
  rw [indice,show 2*(2:ℝ)/(2+1) = 4/3 by norm_num] at h
  exact h

end
end DeuxRegimes
