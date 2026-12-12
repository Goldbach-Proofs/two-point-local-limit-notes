import Item4.Tail
import Item4.Scale
import ElliottCommunity108Assembly

noncomputable section

namespace ElliottItem4

open AllScalesEPSElliott ElliottCommunity108 ElliottCommunity108.Glue Finset Filter MeasureTheory Real
open scoped Classical SchwartzMap

set_option autoImplicit false
set_option Elab.async false

theorem eventual_saving {a t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, exp (-c * scaleU N ^ t) ≤ 1 / scaleU N ^ a := by
  have h := ((tendsto_exp_mul_div_rpow_atTop (a / t) c hc).comp
    ((tendsto_rpow_atTop ht).comp scaleU_tendsto)).eventually_ge_atTop (1 : ℝ)
  filter_upwards [h, scaleU_tendsto.eventually_gt_atTop (0 : ℝ)] with N hN hU
  let u := scaleU N
  change 0 < u at hU
  change 1 ≤ exp (c * u ^ t) / (u ^ t) ^ (a / t) at hN
  rw [← rpow_mul hU.le, show t * (a / t) = a by field_simp] at hN
  have hp := (le_div_iff₀ (rpow_pos_of_pos hU a)).mp hN
  rw [one_mul] at hp
  rw [neg_mul, exp_neg, one_div]
  exact inv_anti₀ (rpow_pos_of_pos hU a) hp

theorem eventual_padding_tail (l : ℕ) (hl : 1 ≤ l) {c : ℝ} (hc : c ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, allowedShift c N h →
      6 * (l : ℝ) * valuationBudget (l*h) / (3/2 : ℝ) ^ ((scaleV N)^2) ≤
        1 / scaleU N ^ (9 / 8 : ℝ) := by
  let A : ℝ := 6 * (l : ℝ) * exp 6 * (log (l : ℝ) + 3)^2
  have ht : (0 : ℝ) < log (3/2) := log_pos (by norm_num)
  have hh := ((tendsto_exp_mul_div_rpow_atTop (25 : ℝ) (log (3/2)) ht).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp scaleU_tendsto)).eventually_ge_atTop A
  filter_upwards [hh, scaleU_tendsto.eventually_ge_atTop (1 : ℝ)] with N hscale hU h ⟨hh, hbound⟩
  let u := scaleU N
  change 1 ≤ u at hU
  have hu0 : 0 < u := zero_lt_one.trans_le hU
  have hlog := logPadding_le hl hh hU hc hbound
  have hq : 1 ≤ l * h := by nlinarith
  have hp : 0 ≤ log ((l*h : ℕ) : ℝ) + 2 := by
    have hlog := log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ ((l*h : ℕ) : ℝ))
    linarith
  have hB := valuationBudget_le hq
  have hA : 6 * (l : ℝ) * valuationBudget (l*h) ≤ A * u ^ 2 := by
    have hP := pow_le_pow_left₀ hp hlog 2
    have hB' := mul_le_mul_of_nonneg_left hP (exp_pos 6).le
    have := mul_le_mul_of_nonneg_left (hB.trans hB') (by positivity : 0 ≤ 6*(l : ℝ))
    simpa only [A, mul_pow, mul_assoc] using this
  change A ≤ exp (log (3/2) * u ^ (1/8 : ℝ)) / (u ^ (1/8 : ℝ)) ^ (25 : ℝ) at hscale
  rw [← rpow_mul hu0.le, show (1 / 8 : ℝ) * 25 = 25 / 8 by norm_num] at hscale
  have hscale' := (le_div_iff₀ (rpow_pos_of_pos hu0 _)).mp hscale
  rw [scaleV_sq hu0.le, rpow_def_of_pos (by norm_num : (0 : ℝ) < 3/2)]
  apply (div_le_div_iff₀ (exp_pos _) (rpow_pos_of_pos hu0 _)).mpr
  rw [one_mul]
  have hr := mul_le_mul_of_nonneg_right hA (rpow_nonneg hu0.le (9/8 : ℝ))
  change 6 * (l : ℝ) * valuationBudget (l*h) * u ^ (9/8 : ℝ) ≤ _ at hr
  rw [← rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num, mul_assoc A, ← rpow_add hu0,
    show (2 : ℝ) + 9/8 = 25/8 by norm_num] at hr
  exact hr.trans hscale'

theorem latticeKernelInputs (η : 𝓢(ℝ, ℂ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ R : ℝ, 1 ≤ R →
      (∀ j : ℤ, ‖smoothingKernel η R j‖ ≤ a * latticeEnvelope R j) ∧
      (∀ j e : ℤ, |(e : ℝ)| ≤ R →
        ‖smoothingKernel η R ((j+e : ℤ) : ℝ) - smoothingKernel η R j‖ ≤
          b * (|(e : ℝ)| / R) * latticeEnvelope R j) := by
  obtain ⟨a, ha, hbound⟩ := smoothingKernel_weight η
  obtain ⟨b, hb, hpert⟩ := smoothingKernel_perturb η
  refine ⟨a, b, ha, hb, ?_⟩
  intro R hR
  have hR0 : 0 < R := by linarith
  refine ⟨?_, ?_⟩
  · intro j
    exact (le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg ((j : ℝ) / R)])).trans
      (hbound hR0 j)
  · intro j e he
    have hp := hpert hR0 j (e : ℝ) (by rw [abs_div, abs_of_pos hR0]; exact (div_le_one hR0).mpr he)
    simpa only [Int.cast_add, abs_div, abs_of_pos hR0] using hp

end ElliottItem4
