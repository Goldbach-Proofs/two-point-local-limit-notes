import Item4.Prefix
import ElliottCommunity108Assembly
import AllScalesEPSElliott.Applications.Joint2DDyadicHelpers
import AllScalesEPSElliott.Stage2Elliott.IntervalPhaseDecay

noncomputable section

namespace ElliottItem4

open AllScalesEPSElliott ElliottCommunity108.Glue Finset Filter MeasureTheory Real
open scoped Classical

set_option autoImplicit false
set_option Elab.async false

def empiricalLaw (N l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode) : Measure (ℤ × ℤ) :=
  weightedPairLaw (shiftedI N l b) (fullPair h m₁ m₂) ((l : ℝ) / N)

instance (N l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode) :
    IsFiniteMeasure (empiricalLaw N l h b m₁ m₂) := by
  unfold empiricalLaw
  infer_instance

theorem empiricalLaw_mass (N l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ) :
    (empiricalLaw N l h b m₁ m₂).real {(k₁, k₂)} =
      (l : ℝ) / N * (countJointDyadic N l h b m₁ m₂ k₁ k₂ : ℝ) := by
  unfold empiricalLaw
  rw [weightedPairLaw_mass _ _ (by positivity)]
  apply congrArg (fun c : ℕ => ((l : ℝ) / N) * (c : ℝ))
  apply congrArg Finset.card
  ext n
  simp [shiftedI, fullPair, countJointDyadic, inCell, and_assoc]

/-- Both sides of the input's symmetric high-frequency estimate are used on the empirical law. -/
theorem empiricalLaw_highFrequency
    (hθ : ModFiveThetaInput) (hC : ColemanVKPrimeSumInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ c ch B : ℝ, 0 < c ∧ 0 < ch ∧ ch ≤ 1 ∧ 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (h : ℕ), allowedShift ch N h → ∀ (l : ℕ), 1 ≤ l → ∀ (b : ℤ) (m₁ m₂ : PrimeCountMode)
      (a₁ a₂ : ℝ), |a₁| ≤ 1 / 2 → |a₂| ≤ 1 / 2 →
      (1 / (log (log N)) ^ (1 / 4 : ℝ) ≤ |a₁| ∨ 1 / (log (log N)) ^ (1 / 4 : ℝ) ≤ |a₂|) →
      ‖charFun2D (empiricalLaw N l h b m₁ m₂) a₁ a₂‖ ≤
        (l : ℝ) * B * exp (-c * sqrt (log (log N))) := by
  obtain ⟨c, hc, ch, hch, B, hB, hhigh⟩ := dyadic_high_frequency_symmetric hθ hC hMRT h007
  let ch' := min ch 1
  refine ⟨c, ch', B, hc, lt_min hch one_pos, min_le_right .., hB, ?_⟩
  filter_upwards [hhigh, eventually_gt_atTop (0 : ℕ)] with N hN hN0 h ⟨hh, hhBound⟩ l hl b m₁ m₂ a₁ a₂ h₁ h₂ ha
  dsimp only at hN
  let f (n : ℕ) := additiveChar a₁ (primeCountVal m₁ n)
  let g (n : ℕ) := additiveChar a₂ (primeCountVal m₂ n)
  let U := log (log (N : ℝ))
  have hhch : (h : ℝ) ≤ exp (ch * sqrt U) :=
    hhBound.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left ..) (sqrt_nonneg U)))
  have hsum : ‖∑ n ∈ shiftedI N l b, f n * g (n+h)‖ ≤ B * N * exp (-c * sqrt U) := by
    unfold shiftedI
    rw [sum_filter]
    rcases ha with haut | haut
    · exact (hN h hh hhch a₁ haut h₁ l b hl f g (primeCountVal_phase_mult m₁ a₁)
        (primeCountVal_phase_mult m₂ a₂)).1 (fun p hp _ => primeCountVal_phase_prime m₁ a₁ hp)
    · exact (hN h hh hhch a₂ haut h₂ l b hl f g (primeCountVal_phase_mult m₁ a₁)
        (primeCountVal_phase_mult m₂ a₂)).2 (fun p hp _ => primeCountVal_phase_prime m₂ a₂ hp)
  unfold charFun2D empiricalLaw
  rw [weightedPairLaw_integral _ _ (by positivity), Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ((l : ℝ) / N) * ‖∑ n ∈ shiftedI N l b, f n * g (n+h)‖ ≤ _
  have hNReal : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hNReal] <;> ring)

end ElliottItem4
