import Item1.Counts

set_option autoImplicit false
set_option Elab.async false

namespace ElliottItem1

open AllScalesEPSElliott Finset Filter MeasureTheory Real
open scoped Classical

noncomputable section

structure BandScale (N w z : ℕ) (v R : ℝ) : Prop where
  n_large : 2 ≤ N
  v_large : 8 ≤ v
  v_small : v ≤ log N/4
  z_large : 2 ≤ z
  z_small : (z:ℝ) ≤ N^(1/v^2:ℝ)
  w_small : w ≤ z
  r_large : 1 ≤ R
  shift_ratio : log (2*N)/(log z*R) ≤ 4/v^2

/-- The existing transfer scale calculation, isolated here so the same \(z,w,v\)
can serve the accepted marked-kernel consumer and the test for the mark mass. -/
theorem band_scale_at_top :
    ∀ᶠ N : ℕ in atTop, let U := log (log N); let R := U^(1/4:ℝ)
      let w := ⌊U⌋₊; let v := U^(1/16:ℝ); let z := ⌊lowPrimeCutoff N U⌋₊
      BandScale N w z v R := by
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  filter_upwards [hut.eventually smoothPair_stage_scales, hut.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ),
    hut.eventually ((tendsto_exp_mul_div_rpow_atTop 2 1 one_pos).eventually_ge_atTop 1)]
    with N hsc hu hN heU
  intro U R w v z
  let Z := lowPrimeCutoff N U
  have hw : (w:ℝ) ≤ U := Nat.floor_le (by change 1 ≤ U at hu; linarith)
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN' : 1 < (N:ℝ) := by linarith
  change 1 ≤ U at hu
  have hU : 0 < U := by linarith
  have hv0 : 0 < v := Real.rpow_pos_of_pos hU _
  obtain ⟨hv8,hvN,hz,hZ,_⟩ := hsc N hN' (by simp)
  change 8 ≤ v at hv8
  change 2 ≤ z at hz
  change Z = (N:ℝ)^(1/v^2 : ℝ) at hZ
  have hv1 : 1 ≤ v := by linarith
  have hvpow (n : ℕ) : v^n=U^((1/16:ℝ)*n) :=
    (Real.rpow_mul_natCast hU.le _ _).symm
  have hR4 : R=v^4 := by dsimp [R]; rw [hvpow]; norm_num
  have hR : 1 ≤ R := hR4 ▸ one_le_pow₀ hv1
  have hZpos : 0 < Z := rpow_pos_of_pos (by linarith : 0 < (N:ℝ)) _
  have hzle : (z:ℝ) ≤ Z := Nat.floor_le hZpos.le
  have hlogz : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have hlogN : log N ≤ 2*v^2*log z := by
    have hzz : Z ≤ (z:ℝ)^2 := by
      have h' := Nat.lt_floor_add_one Z
      change Z < (z:ℝ)+1 at h'
      have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
      nlinarith only [h',hz',sq_nonneg ((z:ℝ)-2)]
    have hl := log_le_log hZpos hzz
    rw [log_pow, hZ, log_rpow (by linarith : 0 < (N:ℝ))] at hl
    norm_num only [Nat.cast_ofNat] at hl
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (sq_pos_of_pos hv0)] at hl
    linarith only [hl]
  have hratio : log (2*N)/(log z*R) ≤ 4/v^2 := by
    have h2 := log_le_log (by norm_num : (0:ℝ)<2) hN2
    rw [log_mul (by norm_num) (by linarith : (N:ℝ)≠0),hR4,
      div_le_div_iff₀ (mul_pos hlogz (pow_pos hv0 _)) (sq_pos_of_pos hv0)]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg v),
      mul_le_mul_of_nonneg_right hlogN (sq_nonneg v)]
  have hwz : w ≤ z := by
    apply Nat.le_floor
    apply hw.trans
    change U ≤ Z
    have hLOG : log (N:ℝ) = exp U := (exp_log (log_pos hN')).symm
    change 1 ≤ exp (1*U)/U^(2:ℝ) at heU
    rw [one_mul, rpow_ofNat, le_div_iff₀ (sq_pos_of_pos hU), one_mul] at heU
    have hv2 : v^2 ≤ U := by
      rw [hvpow]
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hu (by norm_num : (1/16:ℝ)*(2:ℕ) ≤ 1)
    rw [hZ, ← log_le_log_iff hU (rpow_pos_of_pos (zero_lt_one.trans hN') _),
      log_rpow (zero_lt_one.trans hN'),one_div_mul_eq_div,le_div_iff₀ (sq_pos_of_pos hv0),hLOG]
    exact (mul_le_mul (log_le_self hU.le) hv2 (sq_nonneg _) hU.le).trans
      (by simpa only [pow_two] using heU)
  exact ⟨hN,hv8,hvN,hz,hzle.trans_eq hZ,hwz,hR,hratio⟩

theorem gaussian_nonneg (U t : ℝ) : 0 ≤ latticeGaussianMass U t := by
  unfold latticeGaussianMass
  positivity

theorem gaussian_le_zero {U : ℝ} (hU : 0 ≤ U) (t : ℝ) : latticeGaussianMass U t ≤ latticeGaussianMass U 0 := by
  unfold latticeGaussianMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, exp_zero, exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity)

theorem gaussian_le_inv_sqrt {U : ℝ} (hU : 0 < U) (t : ℝ) :
    latticeGaussianMass U t ≤ 1/sqrt U := by
  refine (gaussian_le_zero hU.le t).trans ?_
  simp only [latticeGaussianMass,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,
    sqrt_mul pi_nonneg]
  have hπ : 1 ≤ 2*sqrt π := by nlinarith [sq_sqrt pi_nonneg, sqrt_nonneg π, pi_gt_three]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hπ (sqrt_nonneg U)]

theorem band_atoms_at_top (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N); let w := ⌊U⌋₊; let v := U^(1/16:ℝ); let z := ⌊lowPrimeCutoff N U⌋₊
      let band := z.primesLE \ w.primesLE
      let M := primeModelSum .total (fun p : band => (p:ℕ))
      ∀ k : ℤ, M.real {k} ≤ C/v^8 := by
  obtain ⟨C,hC,hBand⟩ := independent_band_local_limit hM
  refine ⟨C+1,by positivity,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  filter_upwards [hnat.eventually hBand,hut.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)]
    with N hN hU hN2
  intro U w v z band M k
  change 1 ≤ U at hU
  have hu := zero_lt_one.trans_le hU
  have hroot : sqrt U = v^8 := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast hu.le]
    norm_num
  have hle : (w:ℝ) ≤ U := Nat.floor_le hu.le
  have hx : sqrt (N:ℝ)/2 ≤ N := by
    have H := sq_sqrt (Nat.cast_nonneg N)
    have hh : (2:ℝ) ≤ N := by exact_mod_cast hN2
    nlinarith only [hh,H,sq_nonneg (sqrt (N:ℝ)-1)]
  have hmod := hN N hx le_rfl w hle .total k
  have hEq : modelPrimeBand w (lowPrimeCutoff N U) = band := by
    simp [modelPrimeBand,primesTo,band,z]
  change |(primeModelSum .total (fun p : modelPrimeBand w (lowPrimeCutoff N U) => (p:ℕ))).real {k} -
    latticeGaussianMass U k| ≤ C/U at hmod
  rw [hEq] at hmod
  have hg := gaussian_le_inv_sqrt hu (k:ℝ)
  rw [hroot] at hg
  have hU' : v^8 ≤ U := by
    rw [← hroot]
    nlinarith only [(one_le_sqrt.mpr hU), sq_sqrt hu.le, sq_nonneg (sqrt U-1)]
  have hC' : C/U ≤ C/v^8 := div_le_div_of_nonneg_left hC.le (by positivity) hU'
  change |M.real {k} - _| ≤ C/U at hmod
  linarith only [(abs_le.mp hmod).2,hg,hC',show (C+1)/v^8=C/v^8+1/v^8 by ring]

end
end ElliottItem1
