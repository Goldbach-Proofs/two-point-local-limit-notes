import Item4.HighFrequency
import Item4.Rate
import Item4.Model

noncomputable section

namespace ElliottItem4

open AllScalesEPSElliott ElliottCommunity108 ElliottCommunity108.Glue Finset Filter MeasureTheory Real
open scoped Classical SchwartzMap

set_option autoImplicit false
set_option Elab.async false

theorem empiricalLowFrequency (K : exceptionalKernelTransfer) (η : 𝓢(ℝ, ℂ))
    {N l h z : ℕ} {b : ℤ} (m₁ m₂ : PrimeCountMode) {R d E D P a c : ℝ}
    (hR : 1 ≤ R) (hd : 0 ≤ d) (hdR : d ≤ R) (hE : 0 ≤ E) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hker : ∀ j : ℤ, ‖smoothingKernel η R j‖ ≤ a * latticeEnvelope R j)
    (hpert : ∀ j e : ℤ, |(e : ℝ)| ≤ R →
      ‖smoothingKernel η R ((j+e : ℤ) : ℝ) - smoothingKernel η R j‖ ≤
        c * (|(e : ℝ)| / R) * latticeEnvelope R j)
    (hcap : ∀ k : ℤ × ℤ, (primeModel2D m₁ m₂ (shiftedPrimes z l h)).real {k} ≤ P)
    (htransfer : shiftedBandInput N z l h b m₁ m₂ E)
    (hbad : ((l : ℝ) / N) * (((shiftedI N l b).filter (fun n =>
      d < |(((fullPair h m₁ m₂ n).1 - (retainedPair z l h m₁ m₂ n).1 : ℤ) : ℝ)| ∨
      d < |(((fullPair h m₁ m₂ n).2 - (retainedPair z l h m₁ m₂ n).2 : ℤ) : ℝ)|)).card : ℝ) ≤ D) :
    let M := primeModel2D m₁ m₂ (shiftedPrimes z l h)
    ∀ k₁ k₂ : ℤ, ‖smoothed2D (empiricalLaw N l h b m₁ m₂) η R k₁ k₂ -
      smoothed2D M η R k₁ k₂‖ ≤
        c * (2 * a + c) * (d / R) * (P * 4^2 + E / R^2) + (a^2 / R^2) * (2*D + E) := by
  intro M
  have hprob : IsProbabilityMeasure M := shiftedModel_probability l h z m₁ m₂
  letI : IsProbabilityMeasure M := hprob
  obtain ⟨hWs, hWsum⟩ := latticeEnvelope_bound hR
  have hs := sourceK K N z l h b m₁ m₂ hprob R d E D P a c η
    (by positivity) hR hd hdR hE hD hP (by norm_num) ha hc
    (envelope_range_sharp hR) hWs hWsum hker hpert hcap htransfer hbad
  exact weightedPairLaw_smoothing_error (shiftedI N l b) (fullPair h m₁ m₂) M η hR (by positivity) hs

theorem numeric_low_bound {u R d E D P a c C K : ℝ}
    (hu : 1 ≤ u) (hR : 1 ≤ R) (ha : 0 ≤ a) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hE' : E ≤ K / u ^ (9/8 : ℝ)) (hD' : D ≤ 1 / u ^ (9/8 : ℝ))
    (hP' : P ≤ C / u) (hd : 0 ≤ d / R) (hdR : d / R ≤ 1)
    (hratio : d / R = 5 / u ^ (1 / 8 : ℝ)) :
    c * (2 * a + c) * (d / R) * (P * 4^2 + E / R^2) + (a^2 / R^2) * (2*D + E) ≤
      (c * (2 * a + c) * (80 * C + K) + a^2 * (2 + K)) / u ^ (9/8 : ℝ) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hinv : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have he : E / R^2 ≤ E := div_le_self hE hinv
  have haa : a^2 / R^2 ≤ a^2 := div_le_self (sq_nonneg _) hinv
  have h1 : (d/R) * (P*4^2) ≤ (80*C) / u ^ (9/8 : ℝ) := by
    calc
      _ ≤ (d/R) * (C/u * 4^2) := by gcongr
      _ = _ := by
        rw [hratio, show (9 / 8 : ℝ) = 1/8 + 1 by norm_num, rpow_add hu0, rpow_one]
        ring
  have h2 : (d/R) * (E/R^2) ≤ K / u ^ (9/8 : ℝ) :=
    (mul_le_of_le_one_left (by positivity) hdR).trans (he.trans hE')
  have h3 : (a^2 / R^2) * (2*D + E) ≤ a^2 * (2*(1 / u ^ (9/8 : ℝ)) + K / u ^ (9/8 : ℝ)) := by
    apply mul_le_mul haa (add_le_add (mul_le_mul_of_nonneg_left hD' (by norm_num)) hE') <;> positivity
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ c*(2*a+c) by positivity)
  calc
    _ = c*(2*a+c)*((d/R)*(P*4^2)+(d/R)*(E/R^2)) + (a^2/R^2)*(2*D+E) := by ring
    _ ≤ _ := (add_le_add h4 h3).trans_eq (by ring)

end ElliottItem4
