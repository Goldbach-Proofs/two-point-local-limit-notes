import Item4.Main

noncomputable section

namespace ElliottItem4

open AllScalesEPSElliott Real

set_option autoImplicit false
set_option Elab.async false

theorem gaussian2D_lower_window {u δ : ℝ} (hu : 0 < u) {k₁ k₂ : ℤ}
    (hk : (((k₁ : ℝ) - u)^2 + ((k₂ : ℝ) - u)^2) / (2*u) ≤ (1/8 - δ) * log u) :
    u ^ (δ - 9/8 : ℝ) / (2*π) ≤ gaussian2D u k₁ k₂ := by
  rw [gaussian2D_eq_exp_div hu]
  have h := exp_le_exp.mpr (neg_le_neg hk)
  have haux : exp (-((1/8 - δ) * log u)) = u ^ (δ - 1/8 : ℝ) := by
    rw [rpow_def_of_pos hu]
    congr 1
    ring
  rw [haux] at h
  calc
    _ = u ^ (δ - 1/8 : ℝ) / (2*π*u) := by
      rw [show (δ - 9/8 : ℝ) = (δ - 1/8) - 1 by ring, rpow_sub hu, rpow_one]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [neg_div] using h) (by positivity)

/-- The relative bound on the paper's Gaussian window. -/
theorem moving_shift_joint_erdos_kac_relative
    (hθ : ModFiveThetaInput) (hC : ColemanVKPrimeSumInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, 1 ≤ l → ∃ C X₀ : ℝ, 0 < C ∧ 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ h : ℕ, allowedShift c X h → ∀ (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ) (δ : ℝ),
        0 < δ → δ < 1/8 →
        let u := log (log X)
        (((k₁ : ℝ) - u)^2 + ((k₂ : ℝ) - u)^2) / (2*u) ≤ (1/8 - δ) * log u →
        |(((l : ℝ) / X) * (countJointAP X l h b m₁ m₂ k₁ k₂ : ℝ)) / gaussian2D u k₁ k₂ - 1| ≤
          C / u ^ δ := by
  obtain ⟨c, hc, H⟩ := moving_shift_joint_erdos_kac hθ hC hMRT h007
  refine ⟨c, hc, ?_⟩
  intro l hl
  obtain ⟨C, X₀, hC0, hX₀, hAbs⟩ := H l hl
  refine ⟨2*π*C, X₀, by positivity, hX₀, ?_⟩
  intro X hX h hh b m₁ m₂ k₁ k₂ δ _ _ u hk
  have hx : (16 : ℝ) ≤ X := hX₀.trans hX
  have hu0 : 0 < u := by
    change 0 < log (log X)
    apply log_pos
    exact (lt_log_iff_exp_lt (by linarith)).mpr (by linarith [exp_one_lt_three])
  let G := gaussian2D u k₁ k₂
  let A : ℝ := (l : ℝ) / X * (countJointAP X l h b m₁ m₂ k₁ k₂ : ℝ)
  have hgLo : u ^ (δ - 9/8 : ℝ) / (2*π) ≤ G := gaussian2D_lower_window hu0 hk
  have hh0 : 0 < u ^ (δ - 9/8 : ℝ) / (2*π) := by positivity
  have hg0 : 0 < G := hh0.trans_le hgLo
  have hAbs' : |A-G| ≤ C / u^(9/8 : ℝ) := hAbs X hX h hh b m₁ m₂ k₁ k₂
  change |A/G - 1| ≤ _
  rw [show A/G - 1 = (A-G)/G by field_simp [hg0.ne'], abs_div, abs_of_pos hg0]
  calc
    _ ≤ (C / u^(9/8 : ℝ)) / (u ^ (δ - 9/8 : ℝ) / (2*π)) :=
      (div_le_div_of_nonneg_right hAbs' hg0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hh0 hgLo)
    _ = _ := by rw [rpow_sub hu0]; field_simp

end ElliottItem4
