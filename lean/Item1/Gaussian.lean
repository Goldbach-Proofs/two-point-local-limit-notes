import Item1.Scales
import Item1.Model

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace ElliottItem1

open AllScalesEPSElliott MeasureTheory Finset Filter Real
open scoped Classical

noncomputable section

-- The marked case uses the private all-centre estimate from pinned SmoothedModel.
private theorem gaussian_lipschitz {U : ℝ} (hU : 0 < U) (x y : ℝ) :
    |latticeGaussianMass U x - latticeGaussianMass U y| ≤ |x-y|/U := by
  let f (z : ℝ) := exp (-z^2/4)
  have hf (z : ℝ) : HasDerivAt f (-(z/2) * exp (-z^2/4)) z := by
    have hh : HasDerivAt (fun u : ℝ ↦ -u^2 / 4) (-(z/2)) z := by
      convert ((hasDerivAt_pow 2 z).neg.div_const 4) using 1; simp; ring
    simpa only [f, mul_comm] using hh.exp
  have hB (z : ℝ) : ‖deriv f z‖ ≤ 1 := by
    rw [(hf z).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _),
      show -z^2/4 = -(z^2/4) by ring, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    have H := Real.add_one_le_exp (z^2/4)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (|z|/2 - 1), sq_abs z]
  let s := sqrt U
  have hs : 0 < s := sqrt_pos.mpr hU
  have hs2 : s^2 = U := sq_sqrt hU.le
  have H := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hf z).differentiableAt) (fun z _ ↦ hB z) (Set.mem_univ (y/s)) (Set.mem_univ (x/s))
  simp only [one_mul, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hs] at H
  have he (z : ℝ) : latticeGaussianMass U z = f (z/s)/(2*sqrt π*s) := by
    rw [latticeGaussianMass, sqrt_mul pi_nonneg]
    change exp (-z^2/(4*U))/(2*(sqrt π*s)) = f _/_
    unfold f
    rw [← hs2, show -z^2/(4*s^2) = -(z/s)^2/4 by ring]; ring
  rw [he x, he y, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2*sqrt π*s)]
  apply (div_le_div_of_nonneg_right H (by positivity)).trans
  have hπ : 1 ≤ 2*sqrt π := by nlinarith [Real.sq_sqrt pi_nonneg,Real.sqrt_nonneg π,pi_gt_three]
  rw [div_div, div_le_div_iff₀ (by positivity) hU, ← hs2]
  nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (x-y)) (sq_nonneg s)) (sub_nonneg.mpr hπ)]


private theorem class_shift {a b w : ℕ} {T H : ℝ} {j : ℕ × ℕ}
    (hj : j ∈ ratioClasses a b w T H) : |(tauClassShift j : ℝ)| ≤ 2*log H := by
  obtain ⟨_,_,h1,h2⟩ := ratioClass_bounds hj
  obtain ⟨h₁,h₂,_⟩ := ratioClass_admissible hj
  have hbound (v : ℕ) (hv : v ≠ 0) (hvH : (v:ℝ) ≤ H) :
      (v.factorization 2:ℝ) ≤ 2*log H := by
    have hle := Nat.ordProj_le 2 hv
    change 2 ^ v.factorization 2 ≤ v at hle
    have hl := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _)
      ((show (2:ℝ)^v.factorization 2 ≤ v by exact_mod_cast hle).trans hvH)
    rw [Real.log_pow] at hl
    have hh := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α:=ℝ) (v.factorization 2))
    linarith only [hl,hh]
  unfold tauClassShift
  push_cast
  rw [abs_le]
  constructor <;> linarith only [hbound _ (divisorCount_ne_zero h₁) h1,hbound _ (divisorCount_ne_zero h₂) h2,
    Nat.cast_nonneg (α:=ℝ) ((tau j.1).factorization 2),Nat.cast_nonneg (α:=ℝ) ((tau j.2).factorization 2)]

private theorem centre_shift_sum {a b w : ℕ} {U T : ℝ} (hU : 1 ≤ U) (m : ℤ) :
    let S := ratioClasses a b w T U
    |(∑ j ∈ S, smoothPairModelMass w j * latticeGaussianMass U (m+tauClassShift j : ℤ)) -
      (∑ j ∈ S, smoothPairModelMass w j)*latticeGaussianMass U m| ≤ 2*log U/U := by
  intro S
  have hpos := zero_lt_one.trans_le hU
  have hs (j : ℕ × ℕ) (hj : j ∈ S) :
      |latticeGaussianMass U (m+tauClassShift j : ℤ) - latticeGaussianMass U m| ≤ 2*log U/U := by
    have h := gaussian_lipschitz hpos ((m+tauClassShift j : ℤ):ℝ) (m:ℝ)
    have hh := class_shift hj
    simp only [Int.cast_add, add_sub_cancel_left] at h
    simpa only [Int.cast_add] using h.trans (div_le_div_of_nonneg_right hh hpos.le)
  rw [Finset.sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ S, smoothPairModelMass w j*(2*log U/U) := by
      apply sum_le_sum
      intro j hj
      have hWeight : 0 ≤ smoothPairModelMass w j := measureReal_nonneg
      rw [← mul_sub, abs_mul, abs_of_nonneg hWeight]
      exact mul_le_mul_of_nonneg_left (hs j hj) hWeight
    _ = (∑ j ∈ S, smoothPairModelMass w j)*(2*log U/U) := (sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left
      (div_nonneg (mul_nonneg (by norm_num) (log_nonneg hU)) hpos.le)
      (smoothPairModelMass_sum_le_one S (fun _ hj => ratioClass_admissible hj))

theorem marked_gaussian_model (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N); let R := U^(1/4:ℝ); let w := ⌊U⌋₊
      ∀ a b : ℕ, let S := ratioClasses a b w (exp R) U
        |(∑ j ∈ S, smoothPairModelMass w j) - ratioConstant a b| ≤ C/U^(5/8:ℝ) ∧
        ∀ m : ℤ,
          |(∑ j ∈ S, smoothPairModelMass w j*latticeGaussianMass U (m+tauClassShift j : ℤ)) -
            ratioConstant a b*latticeGaussianMass U m| ≤ C/U^(5/8:ℝ) := by
  obtain ⟨D,hD,hTail⟩ := tau_retained_model_moment_at_scale hθ hM
  refine ⟨D+8,by positivity,?_⟩
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hut.eventually hTail, hut.eventually tau_class_budget_scales, hut.eventually_ge_atTop (1:ℝ)]
    with N ht hb hu
  intro U R w a b S
  change 1 ≤ U at hu
  have hU := zero_lt_one.trans_le hu
  let Q := U^(5/8:ℝ)
  let J := tauRetainedPairs w (exp R) U
  have hm := ratio_mass_error (a:=a) (b:=b) hb.1 J (fun _ hj => (tauRetainedPairs_class hj).1)
  change |(∑ j ∈ S, smoothPairModelMass w j) - ratioConstant a b| ≤ _ at hm
  have htail : 1 - ∑ j ∈ J, smoothPairModelMass w j ≤ D/Q := ht
  have hsmall : 2/(w:ℝ) ≤ 4/Q := hb.2.2.2.2.2
  have hactual : |(∑ j ∈ S, smoothPairModelMass w j) - ratioConstant a b| ≤ (D+4)/Q :=
    hm.trans ((add_le_add htail hsmall).trans_eq (by ring))
  have hC : 0 ≤ (D+4)/Q := by positivity
  refine ⟨hactual.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)),?_⟩
  intro m
  let g := latticeGaussianMass U (m:ℝ)
  let M := ∑ j ∈ S, smoothPairModelMass w j
  have hzero : latticeGaussianMass U 0 ≤ 1 := hb.2.2.1
  have hg : 0 ≤ g := gaussian_nonneg _ _
  have hg1 : g ≤ 1 := (gaussian_le_zero hU.le _).trans hzero
  have hmix := centre_shift_sum (a:=a) (b:=b) (w:=w) (T:=exp R) hu m
  have hℓ : (log U)^2/U ≤ 1/Q := hb.2.2.2.2.1
  have hQ : 1/U ≤ 1/Q := one_div_le_one_div_of_le (rpow_pos_of_pos hU _)
    (rpow_le_self_of_one_le hu (by norm_num))
  have hbudget : 2*log U/U ≤ 4/Q := by
    have h := div_le_div_of_nonneg_right
      (by nlinarith only [sq_nonneg (log U-1)] : 2*log U ≤ 2*(1+(log U)^2)) hU.le
    calc
      _ ≤ 2*(1+(log U)^2)/U := h
      _ = 2*(1/U)+2*((log U)^2/U) := by ring
      _ ≤ 2*(1/Q)+2*(1/Q) := add_le_add
        (mul_le_mul_of_nonneg_left hQ (by norm_num)) (mul_le_mul_of_nonneg_left hℓ (by norm_num))
      _ = _ := by ring
  have hm' : |M*g - ratioConstant a b*g| ≤ (D+4)/Q := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hg]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg1).trans hactual
  exact (abs_sub_le _ (M*g) _).trans
    ((add_le_add (hmix.trans hbudget) hm').trans_eq (by ring))

end
end ElliottItem1
