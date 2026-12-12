import Item1.Main

set_option autoImplicit false
set_option Elab.async false

namespace ElliottItem1

open AllScalesEPSElliott Filter Real
open scoped Classical Topology

noncomputable section

private theorem central_gaussian_lower {U δ : ℝ} (hU : 0 < U) (m : ℤ)
    (hm : (m:ℝ)^2/(4*U) ≤ (1/8-δ)*log U) :
    U^(δ-5/8)/(2*sqrt π) ≤ latticeGaussianMass U m := by
  have hE : U^(δ-1/8) ≤ exp (-((m:ℝ)^2/(4*U))) := by
    rw [rpow_def_of_pos hU, exp_le_exp]
    linarith only [hm]
  have hπ : 0 < sqrt π := sqrt_pos.mpr pi_pos
  have hre : U^(δ-5/8) = U^(δ-1/8)/U^(1/2:ℝ) := by
    rw [← rpow_sub hU, show δ-1/8-1/2 = δ-5/8 by ring]
  rw [hre, latticeGaussianMass, sqrt_mul pi_nonneg, sqrt_eq_rpow (x:=U)]
  have h := div_le_div_of_nonneg_right hE
    (show 0 ≤ 2*(sqrt π*U^(1/2:ℝ)) by positivity)
  convert h using 1 <;> field_simp [hπ.ne', (rpow_pos_of_pos hU (1/2:ℝ)).ne']

/-- Relative form of the public local limit in its stated central window. -/
theorem adjacent_divisor_ratio_central (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hoa : Odd a) (hob : Odd b) (hab : a.Coprime b) :
    ∃ c > (0:ℝ), Tendsto (fun X : ℝ => (prefixCount (fun n => oddMark a b (n,n+1)) X:ℝ)/X) atTop (𝓝 c) ∧
      ∃ Crel > (0:ℝ), ∀ᶠ X : ℝ in atTop, let U := log (log X)
        ∀ (δ : ℝ) (m : ℤ), 0 < δ → δ < 1/8 →
          (m:ℝ)^2/(4*U) ≤ (1/8-δ)*log U →
          |((prefixCount (ratioEvent a b m) X:ℝ)/X)/(c*latticeGaussianMass U m) - 1| ≤ Crel/U^δ := by
  obtain ⟨c,hc,hd,C,hC,h⟩ := adjacent_divisor_ratio hθ hV hMRT h007 a b ha hb hoa hob hab
  have hπ : 0 < sqrt π := sqrt_pos.mpr pi_pos
  refine ⟨c,hc,hd,C*(2*sqrt π)/c,by positivity,?_⟩
  filter_upwards [h,(tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop (0:ℝ)]
    with X hX hU
  intro U δ m _ _ hm
  change 0 < U at hU
  let g := latticeGaussianMass U m
  let z := (prefixCount (ratioEvent a b m) X:ℝ)/X
  let d := U^(δ-5/8)/(2*sqrt π)
  have hd₀ : 0 < d := by dsimp [d]; positivity
  have hdg : d ≤ g := central_gaussian_lower hU m hm
  have hg : 0 < c*g := mul_pos hc (hd₀.trans_le hdg)
  have h0 : |z-c*g| ≤ C/U^(5/8:ℝ) := hX m
  change |z/(c*g)-1| ≤ _
  rw [show z/(c*g)-1 = (z-c*g)/(c*g) by
    field_simp [hc.ne', (hd₀.trans_le hdg).ne'], abs_div, abs_of_pos hg]
  calc
    _ ≤ (C/U^(5/8:ℝ))/(c*g) := div_le_div_of_nonneg_right h0 hg.le
    _ ≤ (C/U^(5/8:ℝ))/(c*d) := div_le_div_of_nonneg_left (by positivity) (mul_pos hc hd₀)
      (mul_le_mul_of_nonneg_left hdg hc.le)
    _ = _ := by
      have hpow : U^(5/8:ℝ)*U^(δ-5/8) = U^δ := by
        rw [← rpow_add hU,show (5/8:ℝ)+(δ-5/8)=δ by ring]
      rw [div_div, show U^(5/8:ℝ)*(c*d) = c*(U^(5/8:ℝ)*U^(δ-5/8))/(2*sqrt π) by dsimp [d]; ring,
        hpow]
      field_simp [hc.ne',hπ.ne',(rpow_pos_of_pos hU δ).ne']

end
end ElliottItem1
