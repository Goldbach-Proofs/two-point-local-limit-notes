import Item4.Prefix

noncomputable section

namespace ElliottItem4

open AllScalesEPSElliott Finset Filter MeasureTheory Real
open scoped Classical

set_option autoImplicit false
set_option Elab.async false

def scaleU (N : ℕ) : ℝ := log (log (N : ℝ))
def scaleV (N : ℕ) : ℝ := scaleU N ^ (1 / 16 : ℝ)
def scaleR (N : ℕ) : ℝ := scaleU N ^ (1 / 4 : ℝ)
def scaleZ (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / (scaleV N) ^ 2 : ℝ)⌋₊

theorem scaleU_tendsto : Tendsto scaleU atTop atTop :=
  (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

theorem scaleV_power {N : ℕ} (hU : 0 ≤ scaleU N) (k : ℕ) :
    scaleV N ^ k = scaleU N ^ ((1 / 16 : ℝ) * k) := by
  unfold scaleV
  rw [← rpow_mul_natCast hU]

theorem scaleV_sq {N : ℕ} (hU : 0 ≤ scaleU N) :
    scaleV N ^ 2 = scaleU N ^ (1 / 8 : ℝ) := by rw [scaleV_power hU]; norm_num

theorem scaleR_power {N : ℕ} (hU : 0 ≤ scaleU N) : scaleR N = scaleV N ^ 4 := by
  rw [scaleV_power hU]; unfold scaleR; norm_num

theorem scaleZ_tendsto : Tendsto (fun N : ℕ => (scaleZ N : ℝ)) atTop atTop := by
  have hexp := tendsto_exp_atTop.comp
    ((tendsto_exp_mul_div_rpow_atTop (1 / 8 : ℝ) 1 one_pos).comp scaleU_tendsto)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hexp.eventually_ge_atTop (b + 1), scaleU_tendsto.eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (1 : ℕ)] with N h hU hN
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hlog : exp (scaleU N) = log (N : ℝ) := exp_log (log_pos hN1)
  change b + 1 ≤ exp (exp (1 * scaleU N) / scaleU N ^ (1 / 8 : ℝ)) at h
  rw [one_mul, hlog, ← scaleV_sq hU.le, ← one_div_mul_eq_div, mul_comm, ← rpow_def_of_pos hn0] at h
  have hf := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / (scaleV N)^2 : ℝ))
  change (N : ℝ) ^ (1 / (scaleV N)^2 : ℝ) < (scaleZ N : ℝ) + 1 at hf
  linarith

theorem log_le_scale (x : ℝ) (hx : 1 ≤ x) : log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hx0 (1 / 8 : ℝ))
  rw [log_rpow hx0] at h
  linarith

theorem logPadding_le {l h : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) {u c : ℝ}
    (hu : 1 ≤ u) (hc : c ≤ 1) (hBound : (h : ℝ) ≤ exp (c * sqrt u)) :
    log ((l*h : ℕ) : ℝ) + 2 ≤ (log (l : ℝ) + 3) * u := by
  have hlr : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hhr : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hlogh := log_le_log (zero_lt_one.trans_le hhr) hBound
  rw [log_exp] at hlogh
  have hrt : sqrt u ≤ u := sqrt_le_self_iff.mpr (Or.inr hu)
  have hcu : c * sqrt u ≤ u := (mul_le_of_le_one_left (sqrt_nonneg _) hc).trans hrt
  have hlogl : 0 ≤ log (l : ℝ) := log_nonneg hlr
  push_cast
  rw [log_mul (by positivity) (by positivity)]
  have hx : log (l : ℝ) + 2 ≤ (log (l : ℝ) + 2) * u :=
    le_mul_of_one_le_right (by positivity) hu
  linarith only [hlogh, hcu, hx, show (log (l : ℝ) + 2) * u + u = (log (l : ℝ) + 3) * u by ring]

theorem loglogPadding_le {l h : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) {u c : ℝ}
    (hu : 1 ≤ u) (hc : c ≤ 1) (hBound : (h : ℝ) ≤ exp (c * sqrt u)) :
    log (log ((l*h : ℕ) : ℝ) + 2) ≤ log (log (l : ℝ) + 3) + log u := by
  have hq : (1 : ℝ) ≤ ((l*h : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l*h by nlinarith)
  have hq' := log_nonneg hq
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 := log_nonneg hl'
  have h := log_le_log (by positivity : 0 < log ((l*h : ℕ) : ℝ) + 2) (logPadding_le hl hh hu hc hBound)
  rwa [log_mul (by positivity) (by positivity)] at h

theorem scaleZ_data : ∀ᶠ N : ℕ in atTop,
    16 ≤ scaleU N ∧ 16 ≤ scaleV N ∧ 4 < scaleR N ∧ 2 ≤ scaleZ N ∧
      (scaleZ N : ℝ) ≤ (N : ℝ) ^ (1 / (scaleV N) ^ 2 : ℝ) ∧
      scaleV N ≤ log (N : ℝ) / 8 ∧ 1 ≤ log (scaleZ N : ℝ) ∧
      |log (log (scaleZ N : ℝ)) - scaleU N| ≤ log (scaleU N) + 2 ∧
      log (3 * (N : ℝ)) / log (scaleZ N : ℝ) ≤ 4 * (scaleV N)^2 := by
  have hvt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp scaleU_tendsto
  have hrt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp scaleU_tendsto
  filter_upwards [scaleU_tendsto.eventually_ge_atTop (16 : ℝ), hvt.eventually_ge_atTop (16 : ℝ),
    hrt.eventually_gt_atTop (4 : ℝ), scaleZ_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (16 : ℕ)] with N hU hv hR hz hN
  let u := scaleU N; let v := scaleV N; let z := scaleZ N
  change 16 ≤ u at hU; change 16 ≤ v at hv; change 2 ≤ (z : ℝ) at hz
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hz0 : 0 < (z : ℝ) := by linarith
  have hz1 : 1 < (z : ℝ) := by linarith
  have hlogz : 0 < log (z : ℝ) := log_pos hz1
  have hvalue : 0 < (N : ℝ) ^ (1 / v ^ 2 : ℝ) := rpow_pos_of_pos hN0 _
  have hzHi : (z : ℝ) ≤ (N : ℝ) ^ (1 / v ^ 2 : ℝ) := Nat.floor_le hvalue.le
  have hzLo : (N : ℝ) ^ (1 / v ^ 2 : ℝ) / 2 ≤ z := by
    have hf := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / v ^ 2 : ℝ))
    change (N : ℝ) ^ (1 / v ^ 2 : ℝ) < (z : ℝ) + 1 at hf
    linarith
  have hlogN : log (N : ℝ) = exp u := (exp_log (log_pos hN1)).symm
  have hvsq : v ^ 2 = u ^ (1 / 8 : ℝ) := scaleV_sq hu0.le
  have hlogHi : log (z : ℝ) ≤ log (N : ℝ) / v ^ 2 := by
    have h := log_le_log hz0 hzHi
    rwa [log_rpow hN0, one_div_mul_eq_div] at h
  have hlogLo : log (N : ℝ) / v ^ 2 - log 2 ≤ log (z : ℝ) := by
    have h := log_le_log (by positivity) hzLo
    rwa [log_div hvalue.ne' (by norm_num), log_rpow hN0, one_div_mul_eq_div] at h
  have hu1 : 1 ≤ u := by linarith
  have hpow8 : u ^ (1 / 8 : ℝ) ≤ u := rpow_le_self_of_one_le hu1 (by norm_num)
  have hpow : (u / 4) ^ 4 ≤ exp u := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ u / 4)
      (by linarith [add_one_le_exp (u / 4)] : u / 4 ≤ exp (u / 4)) 4
    rwa [← exp_nat_mul, show (4 : ℕ) * (u / 4) = u by push_cast; ring] at h
  have hu_times : 8 * u ≤ (u / 4) ^ 4 := by
    have h4 : 4 ≤ u / 4 := by linarith
    have hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 3
    have := mul_le_mul_of_nonneg_right hb (show 0 ≤ u / 4 by positivity)
    nlinarith
  have hvle : v ≤ u := rpow_le_self_of_one_le hu1 (by norm_num)
  have hvlog : v ≤ log (N : ℝ) / 8 := by rw [hlogN]; linarith
  have hrange : log (N : ℝ) / (2 * v ^ 2) ≤ log (z : ℝ) := by
    have h4 : 4 ≤ log (N : ℝ) / v ^ 2 := by
      rw [hlogN, hvsq, le_div_iff₀ (rpow_pos_of_pos hu0 _)]
      linarith only [hpow8, hu_times, hpow, hu1]
    have h2x : log (N : ℝ) / (2 * v ^ 2) = (log (N : ℝ) / v ^ 2) / 2 := by ring
    linarith only [log_two_lt_d9, hlogLo, h4, h2x]
  have hllz : |log (log (z : ℝ)) - u| ≤ log u + 2 := by
    have hhi : log (log (z : ℝ)) ≤ u := by
      have h := hlogHi.trans (div_le_self (log_pos hN1).le (by nlinarith [sq_nonneg (v - 16)]))
      exact log_le_log hlogz h
    have hlo : u - log u - 2 ≤ log (log (z : ℝ)) := by
      have h := log_le_log (div_pos (log_pos hN1) (by positivity)) hrange
      rw [log_div (log_pos hN1).ne' (by positivity), log_mul (by norm_num) (by positivity), hvsq,
        log_rpow hu0] at h
      change u - (log 2 + 1 / 8 * log u) ≤ log (log (z : ℝ)) at h
      linarith only [h, log_two_lt_d9, log_nonneg hu1]
    rw [abs_le]
    constructor <;> linarith [log_nonneg hu1]
  have hzLogOne : 1 ≤ log (z : ℝ) := by
    have h4 : 4 ≤ log (N : ℝ) / v ^ 2 := by
      rw [hlogN, hvsq, le_div_iff₀ (rpow_pos_of_pos hu0 _)]
      linarith only [hpow8, hu_times, hpow, hu1]
    linarith only [hlogLo, h4, log_two_lt_d9]
  have hratio : log (3 * (N : ℝ)) / log (z : ℝ) ≤ 4 * v ^ 2 := by
    have h3N : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
    have h3 := log_le_log (by norm_num : (0 : ℝ) < 3) h3N
    have hmul := (div_le_iff₀ (show 0 < 2 * v ^ 2 by positivity)).mp hrange
    rw [div_le_iff₀ hlogz, log_mul (by norm_num) hN0.ne']
    nlinarith only [h3, hmul]
  exact ⟨hU, hv, hR, by exact_mod_cast hz, hzHi, hvlog, hzLogOne, hllz, hratio⟩

end ElliottItem4
