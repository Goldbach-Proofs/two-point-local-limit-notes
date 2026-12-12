import AllScalesEPSElliott.Applications.Joint2DSmoothing
import AllScalesEPSElliott.Applications.ShiftedOmegaHelpers

noncomputable section

namespace ElliottItem4

open AllScalesEPSElliott Finset Filter Real
open scoped Classical

set_option autoImplicit false
set_option Elab.async false

def inCell (l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ) (n : ℕ) : Prop :=
  (n : ℤ) ≡ b [ZMOD (l : ℤ)] ∧
  (primeCountVal m₁ n : ℤ) = k₁ ∧ (primeCountVal m₂ (n + h) : ℤ) = k₂

def countJointAP (X : ℝ) (l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter (inCell l h b m₁ m₂ k₁ k₂)).card

def countJointDyadic (N l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ) : ℕ :=
  ((Ico N (2 * N)).filter (inCell l h b m₁ m₂ k₁ k₂)).card

def allowedShift (c X : ℝ) (h : ℕ) : Prop :=
  1 ≤ h ∧ (h : ℝ) ≤ exp (c * sqrt (log (log X)))

def DyadicContract (c : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (h : ℕ), allowedShift c N h → ∀ (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ),
      |((l : ℝ) / N) * (countJointDyadic N l h b m₁ m₂ k₁ k₂ : ℝ) -
        gaussian2D (log (log N)) k₁ k₂| ≤ C / (log (log N)) ^ (9 / 8 : ℝ)

theorem gaussian2D_le_inv {U : ℝ} (hU : 0 < U) (k₁ k₂ : ℤ) :
    gaussian2D U k₁ k₂ ≤ 1 / U := by
  rw [gaussian2D_eq_exp_div hU]
  have hE : exp (-(((k₁ : ℝ) - U) ^ 2 + ((k₂ : ℝ) - U) ^ 2) / (2 * U)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  calc
    _ ≤ 1 / (2 * π * U) := div_le_div_of_nonneg_right hE (by positivity)
    _ ≤ 1 / U := one_div_le_one_div_of_le hU (by nlinarith [pi_gt_three])

private theorem blockLogLog {X : ℝ} (hX : 16 ≤ X) {N : ℕ}
    (hNlo : sqrt X / 2 ≤ (N : ℝ)) (hNhi : (N : ℝ) ≤ X) :
    log (log X) - log 4 ≤ log (log N) ∧ log (log N) ≤ log (log X) := by
  have hXpos : 0 < X := by linarith
  have hroot : 4 ≤ sqrt X := by
    have : (4 : ℝ) = sqrt 16 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [this]; exact sqrt_le_sqrt hX
  have hxle : sqrt X / 2 ≤ X / 2 := by
    nlinarith [sq_sqrt hXpos.le, sq_nonneg (sqrt X - 1), hX]
  exact ⟨(dyadic_loglog_variation hX ⟨le_rfl, hxle⟩).1.trans
      (log_le_log (log_pos (by linarith)) (log_le_log (by linarith) hNlo)),
    log_le_log (log_pos (by linarith)) (log_le_log (by linarith) hNhi)⟩

theorem joint_prefix_of_dyadic {c : ℝ} (hc : 0 < c) (hdyadic : DyadicContract c) :
    ∀ l : ℕ, 1 ≤ l → ∃ C X₀ : ℝ, 0 < C ∧ 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ h : ℕ, allowedShift (c / 2) X h → ∀ (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ),
        |((l : ℝ) / X) * (countJointAP X l h b m₁ m₂ k₁ k₂ : ℝ) -
          gaussian2D (log (log X)) k₁ k₂| ≤ C / (log (log X)) ^ (9 / 8 : ℝ) := by
  intro l hl
  obtain ⟨C, hC, hdyad⟩ := hdyadic l hl
  have hlr : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  let ι := ℕ × ℤ × PrimeCountMode × PrimeCountMode × ℤ × ℤ
  let P (i : ι) : ℕ → Prop := inCell l i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
  let D (i : ι) (u : ℝ) : ℝ := (1 / (l : ℝ)) * gaussian2D u i.2.2.2.2.1 i.2.2.2.2.2
  let AO (X : ℝ) (i : ι) : Prop := allowedShift (c / 2) X i.1
  let AI (N : ℕ) (i : ι) : Prop := allowedShift c N i.1
  have hlog := tendsto_log_atTop.comp tendsto_log_atTop
  have hallow : ∀ᶠ X : ℝ in atTop, ∀ i, AO X i → ∀ N : ℕ,
      sqrt X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ X → AI N i := by
    filter_upwards [eventually_ge_atTop (16 : ℝ), hlog.eventually_ge_atTop (2 * log 4)]
      with X hX hU i ⟨h1, h2⟩ N hNlo hNhi
    change 2 * log 4 ≤ log (log X) at hU
    have hlower := (blockLogLog hX hNlo hNhi).1
    have hU0 : 0 ≤ log (log X) := le_trans (by positivity [log_pos (by norm_num : (1 : ℝ) < 4)]) hU
    have hhalf : log (log X) / 2 ≤ log (log N) := by linarith
    have hrt : sqrt (log (log X)) / 2 ≤ sqrt (log (log N)) := by
      have hsq2 : sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hs := Real.sqrt_le_sqrt hhalf
      rw [sqrt_div hU0] at hs
      exact (div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.mpr (by norm_num)) hsq2).trans hs
    refine ⟨h1, h2.trans (exp_le_exp.mpr ?_)⟩
    have := mul_le_mul_of_nonneg_left hrt hc.le
    linarith
  have hsmall : (1 : ℝ) / l ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hl) hlr.le
  have hDbdd : ∀ᶠ U : ℝ in atTop, ∀ i, |D i U| ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU i
    have hU0 : 0 < U := by linarith
    dsimp [D]
    rw [abs_of_nonneg (mul_nonneg (by positivity) (gaussian2D_nonneg _ _ _))]
    exact (mul_le_of_le_one_left (gaussian2D_nonneg _ _ _) hsmall).trans
      ((gaussian2D_le_inv hU0 _ _).trans ((div_le_one hU0).mpr hU))
  have hDvar : ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, sqrt X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ X → ∀ i,
      |D i (log (log N)) - D i (log (log X))| ≤ (12 * log 4) / (log (log X)) ^ (9 / 8 : ℝ) := by
    filter_upwards [eventually_ge_atTop (16 : ℝ), hlog.eventually_ge_atTop (max 2 (2 * log 4))]
      with X hX hU N hNlo hNhi i
    let u := log (log X); let v := log (log N)
    change max 2 (2 * log 4) ≤ u at hU
    have hu : 1 ≤ u := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left ..).trans hU)
    have hu0 : 0 < u := by linarith
    have hu' : 2 * log 4 ≤ u := (le_max_right ..).trans hU
    have ⟨hVlo, hVhi⟩ := blockLogLog hX hNlo hNhi
    have hhalf : u / 2 ≤ v := by dsimp [u, v]; linarith
    have hdist : |v - u| ≤ log 4 := by
      have hle : v ≤ u := hVhi
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      dsimp [u, v]; linarith
    have hexp : u ^ (9 / 8 : ℝ) ≤ u ^ (3 / 2 : ℝ) := rpow_le_rpow_of_exponent_le hu (by norm_num)
    dsimp only [D]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / l)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hsmall).trans ((gaussian2D_var_V hu hhalf _ _).trans ?_)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity [log_pos (by norm_num : (1 : ℝ) < 4)])
        (rpow_pos_of_pos hu0 _) hexp)
  have hblocks : ∀ᶠ N : ℕ in atTop, ∀ i, AI N i →
        |(((Ico N (2 * N)).filter (P i)).card : ℝ) / N - D i (log (log N))| ≤
          (C / (l : ℝ)) / (log (log N)) ^ (9 / 8 : ℝ) := by
    filter_upwards [hdyad, eventually_gt_atTop (0 : ℕ)] with N hN hN0 i hi
    have h := hN i.1 hi i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
    let A : ℝ := ((Ico N (2 * N)).filter (P i)).card
    let G := gaussian2D (log (log N)) i.2.2.2.2.1 i.2.2.2.2.2
    change |(l : ℝ) / N * A - G| ≤ _ at h
    change |A / N - (1 / (l : ℝ)) * G| ≤ _
    calc
      _ = |(1 / (l : ℝ)) * ((l : ℝ) / N * A - G)| := by
        congr 1
        field_simp [hlr.ne']
      _ = (1 / (l : ℝ)) * |(l : ℝ) / N * A - G| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / l)]
      _ ≤ (1 / (l : ℝ)) * (C / (log (log N)) ^ (9 / 8 : ℝ)) := by gcongr
      _ = _ := by ring
  obtain ⟨K, hK, hp⟩ := pred_prefix_of_dyadic_generic P D AO AI
    (by norm_num : (0 : ℝ) < 9 / 8) (by positivity [log_pos (by norm_num : (1 : ℝ) < 4)])
    (div_pos hC hlr) hallow hDbdd hDvar hblocks
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hp
  refine ⟨(l : ℝ) * K, max 16 X₁, by positivity, le_max_left .., ?_⟩
  intro X hX h hh b m₁ m₂ k₁ k₂
  have hbound := hX₁ X ((le_max_right ..).trans hX) (h, b, m₁, m₂, k₁, k₂) hh
  let A : ℝ := countJointAP X l h b m₁ m₂ k₁ k₂
  let G := gaussian2D (log (log X)) k₁ k₂
  change |A / X - (1 / (l : ℝ)) * G| ≤ _ at hbound
  change |(l : ℝ) / X * A - G| ≤ _
  calc
    _ = |(l : ℝ) * (A / X - (1 / (l : ℝ)) * G)| := by
      congr 1
      field_simp [hlr.ne']
    _ = (l : ℝ) * |A / X - (1 / (l : ℝ)) * G| := by
      rw [abs_mul, abs_of_nonneg hlr.le]
    _ ≤ (l : ℝ) * (K / (log (log X)) ^ (9 / 8 : ℝ)) := by gcongr
    _ = _ := by ring

end ElliottItem4
