import TwoPointUnconditional

set_option autoImplicit false
set_option Elab.async false
#print axioms AllScalesEPSElliott.Community.proved_mod_five_theta_input
#print axioms AllScalesEPSElliott.Community.proved_coleman_vk_input
#print axioms AllScalesEPSElliott.Community.proved_mrt_short_exp_input
#print axioms AllScalesEPSElliott.Community.proved_oai007_input
#print axioms ElliottItem1.adjacent_divisor_ratio_unconditional
#print axioms ElliottItem1.adjacent_divisor_ratio_central_unconditional

noncomputable section

namespace TwoPoint.RecheckItem1

open AllScalesEPSElliott Filter Real
open scoped Classical Topology

set_option autoImplicit false
set_option Elab.async false

private def divisorCount (n : ℕ) : ℕ := n.divisors.card

private def oddComponent (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

private def frequency (P : ℕ → Prop) (X : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊X⌋₊).filter P).card : ℝ) / X

private def densityMark (a b n : ℕ) : Prop :=
  b * oddComponent (divisorCount (n + 1)) = a * oddComponent (divisorCount n)

private def exactRatio (a b : ℕ) (m : ℤ) (n : ℕ) : Prop :=
  (divisorCount (n + 1) : ℚ) / (divisorCount n : ℚ) = (2 : ℚ) ^ m * (a : ℚ) / (b : ℚ)

private def gaussian (U : ℝ) (m : ℤ) : ℝ :=
  exp (-(m : ℝ) ^ 2 / (4 * U)) / (2 * sqrt (π * U))

private theorem frequency_eq (P : ℕ → Prop) (X : ℝ) :
    frequency P X = (ElliottItem1.prefixCount P X : ℝ) / X := rfl

private theorem densityFunction_eq (a b : ℕ) :
    frequency (densityMark a b) =
      (fun X : ℝ =>
        (ElliottItem1.prefixCount (fun n => ElliottItem1.oddMark a b (n, n + 1)) X : ℝ) / X) := rfl

private theorem exactRatio_eq (a b : ℕ) (m : ℤ) :
    exactRatio a b m = ElliottItem1.ratioEvent a b m := rfl

private theorem gaussian_eq (U : ℝ) (m : ℤ) :
    gaussian U m = latticeGaussianMass U m := rfl

theorem expanded_adjacent_divisor_ratio :
  ∀ a b : ℕ, 0 < a → 0 < b → Odd a → Odd b → a.Coprime b →
    ∃ c > (0 : ℝ), Tendsto (frequency (densityMark a b)) atTop (𝓝 c) ∧
    ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ m : ℤ,
      let U := log (log X)
      |frequency (exactRatio a b m) X - c * gaussian U m| ≤ C / U ^ (5 / 8 : ℝ) := by
  simpa only [frequency_eq, densityFunction_eq, exactRatio_eq, gaussian_eq] using
    ElliottItem1.adjacent_divisor_ratio_unconditional

#print axioms TwoPoint.RecheckItem1.expanded_adjacent_divisor_ratio

theorem expanded_adjacent_divisor_ratio_central :
  ∀ a b : ℕ, 0 < a → 0 < b → Odd a → Odd b → a.Coprime b →
    ∃ c > (0 : ℝ), Tendsto (frequency (densityMark a b)) atTop (𝓝 c) ∧
    ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      let U := log (log X)
      ∀ (δ : ℝ) (m : ℤ), 0 < δ → δ < 1 / 8 →
        (m : ℝ) ^ 2 / (4 * U) ≤ (1 / 8 - δ) * log U →
        |frequency (exactRatio a b m) X / (c * gaussian U m) - 1| ≤ C / U ^ δ := by
  simpa only [frequency_eq, densityFunction_eq, exactRatio_eq, gaussian_eq] using
    ElliottItem1.adjacent_divisor_ratio_central_unconditional

#print axioms TwoPoint.RecheckItem1.expanded_adjacent_divisor_ratio_central

end TwoPoint.RecheckItem1
end
#print axioms ElliottItem4.moving_shift_joint_erdos_kac_unconditional
#print axioms ElliottItem4.moving_shift_joint_erdos_kac_relative_unconditional

noncomputable section

namespace TwoPoint.RecheckItem4

open AllScalesEPSElliott Real
open scoped Classical

set_option autoImplicit false
set_option Elab.async false

private def countFactors : PrimeCountMode → ℕ → ℕ
  | .total, n => ArithmeticFunction.cardFactors n
  | .distinct, n => n.primeFactors.card

private def frequency (X : ℝ) (l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode)
    (k₁ k₂ : ℤ) : ℝ :=
  ((l : ℝ) / X) * (((Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ =>
    (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
    (countFactors m₁ n : ℤ) = k₁ ∧ (countFactors m₂ (n + h) : ℤ) = k₂)).card : ℝ)

private theorem frequency_eq (X : ℝ) (l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode)
    (k₁ k₂ : ℤ) :
    frequency X l h b m₁ m₂ k₁ k₂ =
      ((l : ℝ) / X) * (ElliottItem4.countJointAP X l h b m₁ m₂ k₁ k₂ : ℝ) := by
  unfold frequency ElliottItem4.countJointAP
  apply congrArg (fun k : ℕ => ((l : ℝ) / X) * (k : ℝ))
  apply congrArg Finset.card
  ext n
  rw [Finset.mem_filter, Finset.mem_filter]
  cases m₁ <;> cases m₂ <;> rfl

private def inShiftRange (c X : ℝ) (h : ℕ) : Prop :=
  1 ≤ h ∧ (h : ℝ) ≤ exp (c * sqrt (log (log X)))

theorem expanded_moving_shift_joint_erdos_kac :
  ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, 1 ≤ l → ∃ C X₀ : ℝ, 0 < C ∧ 16 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ h : ℕ, inShiftRange c X h →
    ∀ (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ),
      |frequency X l h b m₁ m₂ k₁ k₂ - gaussian2D (log (log X)) k₁ k₂| ≤
        C / (log (log X)) ^ (9 / 8 : ℝ) := by
  simpa only [frequency_eq, inShiftRange, ElliottItem4.allowedShift] using
    ElliottItem4.moving_shift_joint_erdos_kac_unconditional

#print axioms TwoPoint.RecheckItem4.expanded_moving_shift_joint_erdos_kac

theorem expanded_moving_shift_joint_erdos_kac_relative :
  ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, 1 ≤ l → ∃ C X₀ : ℝ, 0 < C ∧ 16 ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ h : ℕ, inShiftRange c X h →
    ∀ (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ) (δ : ℝ), 0 < δ → δ < 1 / 8 →
      let U := log (log X)
      (((k₁ : ℝ) - U) ^ 2 + ((k₂ : ℝ) - U) ^ 2) / (2 * U) ≤ (1 / 8 - δ) * log U →
        |frequency X l h b m₁ m₂ k₁ k₂ / gaussian2D U k₁ k₂ - 1| ≤ C / U ^ δ := by
  simpa only [frequency_eq, inShiftRange, ElliottItem4.allowedShift] using
    ElliottItem4.moving_shift_joint_erdos_kac_relative_unconditional

#print axioms TwoPoint.RecheckItem4.expanded_moving_shift_joint_erdos_kac_relative

example : ∀ {U : ℝ}, 0 < U → ∀ k₁ k₂ : ℤ,
  gaussian2D U k₁ k₂ =
    exp (-(((k₁ : ℝ) - U) ^ 2 + ((k₂ : ℝ) - U) ^ 2) / (2 * U)) / (2 * π * U) := gaussian2D_eq_exp_div

end TwoPoint.RecheckItem4
end
