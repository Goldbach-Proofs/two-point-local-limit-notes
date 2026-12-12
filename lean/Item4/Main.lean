import Item4.Smoothing
import CommunityInputs122
import AllScalesEPSElliott.Community.DischargedInputs

noncomputable section

namespace ElliottItem4

open AllScalesEPSElliott ElliottCommunity108.Glue Finset Filter MeasureTheory Real
open scoped Classical SchwartzMap

set_option autoImplicit false
set_option Elab.async false

set_option maxHeartbeats 500000 in
theorem moving_joint_dyadic_llt (hθ : ModFiveThetaInput) (hC : ColemanVKPrimeSumInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ ch : ℝ, 0 < ch ∧ DyadicContract ch := by
  obtain ⟨q, ch, B, hq, hch, hch1, hB, hhigh⟩ := empiricalLaw_highFrequency hθ hC hMRT h007
  obtain ⟨η, heven, hone, hoff, _⟩ := exists_eps_cutoff
  obtain ⟨a, c, ha, hc, hkernel⟩ := latticeKernelInputs η
  obtain ⟨A, hA, hmodelSmooth⟩ := smoothed2D_gaussian_error η (hone 0 (by norm_num)) hoff
  obtain ⟨K, hK, t, ht, htransfer⟩ := shiftedBand_from_source
    proved_fundamental_sieve_input proved_smooth_number_tail_input
  refine ⟨ch, hch, ?_⟩
  intro l hl
  obtain ⟨C, hCpos, hmodel⟩ := shiftedModel_bound proved_mertens_input hl hch1
  let L := (l : ℝ) * K
  let Uη := 1 + (SchwartzMap.seminorm ℝ 0 0 η) ^ 2
  let Hlow := c*(2*a+c)*(80*(C+1)+L) + a^2*(2+L)
  let Cdyad := Uη * ((l : ℝ)*B) + Hlow + A*(C+1) + 1
  refine ⟨Cdyad, by dsimp [Cdyad, Uη, Hlow, L]; positivity, ?_⟩
  have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hmodsize := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hnat).eventually_ge_atTop (l : ℝ)
  filter_upwards [scaleZ_data, eventual_saving (a := 9/8) (t := 1/16) (by norm_num) ht,
    eventual_saving (a := 9/8) (t := 1/2) (by norm_num) hq, eventual_padding_tail l hl hch1,
    hhigh, hmodel, hmodsize, eventually_ge_atTop (16 : ℕ)]
    with N hs htrSave hhSave htail hhighN hmodelN hlN hN h hshift b m₁ m₂ k₁ k₂
  let u := scaleU N; let v := scaleV N; let R := scaleR N; let z := scaleZ N
  let E := L * exp (-t * v)
  let D := 1 / u ^ (9 / 8 : ℝ)
  let P := (C+1) / u
  let d := 5*v^2
  let M := primeModel2D m₁ m₂ (shiftedPrimes z l h)
  have hl0 : 0 < l := by omega
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < N := by omega
  have hu16 : 16 ≤ u := hs.1
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hv16 : 16 ≤ v := hs.2.1
  have hv0 : 0 < v := by linarith
  have hR4 : 4 < R := hs.2.2.1
  have hR1 : 1 ≤ R := by linarith
  have hz2 : 2 ≤ z := hs.2.2.2.1
  have hlogRatio : log (3*(N : ℝ)) / log z ≤ 4*v^2 := hs.2.2.2.2.2.2.2.2
  have hhh : 1 ≤ h := hshift.1
  have hh0 : 0 < h := by omega
  have hshiftB : (h : ℝ) ≤ exp (ch * sqrt u) := hshift.2
  have hhN : h ≤ N := by
    have hcU : ch * sqrt u ≤ u := (mul_le_of_le_one_left (sqrt_nonneg _) hch1).trans
      (sqrt_le_self_iff.mpr (Or.inr hu1))
    have hLog := hshiftB.trans ((exp_le_exp.mpr hcU).trans_eq (exp_log (log_pos hN1)))
    have hNreal : (h : ℝ) ≤ N :=
      hLog.trans ((log_le_sub_one_of_pos (zero_lt_one.trans hN1)).trans (by linarith))
    exact_mod_cast hNreal
  have hvSq : v^2 = u ^ (1 / 8 : ℝ) := scaleV_sq hu0.le
  have hRPow : R = v^4 := scaleR_power hu0.le
  have hdR : d ≤ R := by
    dsimp [d]
    rw [hRPow, show v^4 = v^2*v^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (v-16)] : (5 : ℝ) ≤ v^2) (sq_nonneg v)
  have hratio : d/R = 5/u^(1/8 : ℝ) := by
    rw [hRPow, ← hvSq]
    dsimp [d]
    field_simp [hv0.ne']
  have hE' : E ≤ L * D := mul_le_mul_of_nonneg_left htrSave (by dsimp [L]; positivity)
  have htf : shiftedBandInput N z l h b m₁ m₂ E :=
    htransfer hN1 hv16 hs.2.2.2.2.2.1 hz2 hs.2.2.2.2.1 hl hlN hhh hhN m₁ m₂
  have htBad := retainedPair_bad_mass Integration122.acceptedV (b := b) hN0 (by omega : 1 < z) hl0 hh0 hhN
    (v^2) d (by dsimp [d]; linarith only [hlogRatio]) m₁ m₂
  have hbad := htBad.trans (htail h hshift)
  have hcap (k : ℤ × ℤ) : M.real {k} ≤ P := by
    obtain ⟨k₁, k₂⟩ := k
    exact (hmodelN h hshift m₁ m₂ k₁ k₂).2
  have hMprob : IsProbabilityMeasure M := shiftedModel_probability l h z m₁ m₂
  obtain ⟨hker, hpert⟩ := hkernel R hR1
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hE0 : 0 ≤ E := by dsimp [E, L]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hR0 : 0 < R := by linarith
  have hkE : E ≤ L / u ^ (9/8 : ℝ) := by simpa [D, div_eq_mul_inv] using hE'
  have hlow := empiricalLowFrequency Integration122.acceptedK η m₁ m₂ hR1
    hd0 hdR hE0 hD0 hP0 ha hc hker hpert hcap htf hbad k₁ k₂
  have hbudget := numeric_low_bound hu1 hR1 ha hc hL0
    (by positivity : 0 ≤ C+1) hE0 hD0 hP0 hkE (le_refl D) (le_refl P)
    (div_nonneg hd0 hR0.le) ((div_le_one hR0).mpr hdR) hratio
  have hlow' : ‖smoothed2D (empiricalLaw N l h b m₁ m₂) η R k₁ k₂ - smoothed2D M η R k₁ k₂‖ ≤ Hlow * D :=
    (hlow.trans hbudget).trans_eq (by dsimp [Hlow, D]; ring)
  have hhi := point_mass_unsmoothing_2D (empiricalLaw N l h b m₁ m₂) η heven hone hoff hR4
    (by positivity : 0 ≤ (l : ℝ) * B * exp (-q * sqrt u))
    (hhighN h hshift l hl b m₁ m₂) k₁ k₂
  have hhi' : ‖((empiricalLaw N l h b m₁ m₂).real {(k₁,k₂)} : ℂ) -
     smoothed2D (empiricalLaw N l h b m₁ m₂) η R k₁ k₂‖ ≤ Uη * ((l : ℝ) * B) * D := by
    refine hhi.trans ?_
    change exp (-q * u ^ (1/2 : ℝ)) ≤ D at hhSave
    rw [← sqrt_eq_rpow] at hhSave
    have h := mul_le_mul_of_nonneg_left hhSave (by dsimp [Uη]; positivity : 0 ≤ Uη * ((l : ℝ) * B))
    simpa only [Uη, mul_assoc] using h
  have hmodelSm := hmodelSmooth M hu0 (by linarith : 2 < R) (by positivity : 0 ≤ C/u^(9/8 : ℝ))
    (fun i j => (hmodelN h hshift m₁ m₂ i j).1) k₁ k₂
  have hR' : R/u^(3/2 : ℝ) ≤ D := by
    change u^(1/4 : ℝ)/u^(3/2 : ℝ) ≤ _
    rw [← rpow_sub hu0, show (1/4 : ℝ) - 3/2 = -(5/4 : ℝ) by norm_num, rpow_neg hu0.le]
    change (u ^ (5/4 : ℝ))⁻¹ ≤ 1/u^(9/8 : ℝ)
    rw [one_div]
    exact inv_anti₀ (rpow_pos_of_pos hu0 (9/8 : ℝ))
      (rpow_le_rpow_of_exponent_le hu1 (by norm_num : (9/8 : ℝ) ≤ 5/4))
  have hmodelSm' : ‖smoothed2D M η R k₁ k₂ - (gaussian2D u k₁ k₂ : ℂ)‖ ≤ A*(C+1)*D := by
    calc
      _ ≤ A * (C/u^(9/8 : ℝ) + R/u^(3/2 : ℝ)) := hmodelSm
      _ ≤ A * (C/u^(9/8 : ℝ) + D) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hR') hA
      _ = _ := by dsimp [D]; ring
  have ht := (norm_sub_le_norm_sub_add_norm_sub _ (smoothed2D (empiricalLaw N l h b m₁ m₂) η R k₁ k₂) _).trans
    (add_le_add hhi' ((norm_sub_le_norm_sub_add_norm_sub _ (smoothed2D M η R k₁ k₂) _).trans
      (add_le_add hlow' hmodelSm')))
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, empiricalLaw_mass] at ht
  change |(l : ℝ) / N * (countJointDyadic N l h b m₁ m₂ k₁ k₂ : ℝ) - gaussian2D u k₁ k₂| ≤ Cdyad / u^(9/8 : ℝ)
  refine ht.trans ?_
  have hD : 0 ≤ D := by dsimp [D]; positivity
  dsimp only [Cdyad]
  rw [show (Uη * ((l : ℝ)*B) + Hlow + A*(C+1) + 1)/u^(9/8 : ℝ) =
    Uη * ((l : ℝ)*B) * D + (Hlow * D + A*(C+1)*D) + D by dsimp [D]; ring]
  exact le_add_of_nonneg_right hD

/-- Public item 4. The shift-window constant is absolute and precedes the choice of modulus. -/
theorem moving_shift_joint_erdos_kac (hθ : ModFiveThetaInput) (hC : ColemanVKPrimeSumInput)
    (hMRT : MRTShortExponentialInput) (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, 1 ≤ l → ∃ C X₀ : ℝ, 0 < C ∧ 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ h : ℕ, allowedShift c X h → ∀ (b : ℤ) (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ),
        |((l : ℝ) / X) * (countJointAP X l h b m₁ m₂ k₁ k₂ : ℝ) -
          gaussian2D (log (log X)) k₁ k₂| ≤ C / (log (log X)) ^ (9 / 8 : ℝ) := by
  obtain ⟨ch, hch, hdyad⟩ := moving_joint_dyadic_llt hθ hC hMRT h007
  exact ⟨ch / 2, by positivity, joint_prefix_of_dyadic hch hdyad⟩

end ElliottItem4
