import Item4.Scale
import ElliottCommunity108Glue

noncomputable section

namespace ElliottItem4

open AllScalesEPSElliott Finset Filter MeasureTheory Real
open scoped Classical

set_option autoImplicit false
set_option Elab.async false

theorem shiftedPrimes_prime (l h z : ℕ) : ∀ p ∈ shiftedPrimes z l h, p.Prime :=
  fun _ hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

theorem shiftedModel_probability (l h z : ℕ) (m₁ m₂ : PrimeCountMode) :
    IsProbabilityMeasure (primeModel2D m₁ m₂ (shiftedPrimes z l h)) := by
  let S := shiftedPrimes z l h
  have (p : S) : IsProbabilityMeasure (jumpLaw .total (((p : ℕ) : ℝ)⁻¹)) := by
    have hp : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (shiftedPrimes_prime l h z p p.2).two_le
    exact jumpLaw_isProbability _ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) hp)
  change IsProbabilityMeasure (Measure.map _ (independentJumpLaw .total (fun p : S => (p : ℕ))))
  have hprob : IsProbabilityMeasure (independentJumpLaw .total (fun p : S => (p : ℕ))) := by
    unfold independentJumpLaw
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr hprob

def retainedVariance (l h z : ℕ) : ℝ :=
  ∑ p ∈ (shiftedPrimes z l h).filter (5 ≤ ·), (p : ℝ)⁻¹

theorem retainedVariance_gap {l h z : ℕ} (hl : 1 ≤ l) (hh : 1 ≤ h) :
    |primeMass (Nat.primesLE z) - retainedVariance l h z| ≤
      7 + log (log ((l * h : ℕ) : ℝ) + 2) := by
  let S := (shiftedPrimes z l h).filter (5 ≤ ·)
  have hsub : S ⊆ Nat.primesLE z := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hsplit : primeMass (Nat.primesLE z) - retainedVariance l h z =
      ∑ p ∈ Nat.primesLE z \ S, (p : ℝ)⁻¹ := by
    unfold primeMass
    change (∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹) - ∑ p ∈ S, (p : ℝ)⁻¹ = _
    rw [← sum_sdiff hsub]
    ring
  rw [hsplit, abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  have hsmall : (∑ p ∈ (Nat.primesLE z).filter (· < 5), (p : ℝ)⁻¹) ≤ 4 := by
    have hsub' : (Nat.primesLE z).filter (· < 5) ⊆ Finset.range 5 :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    exact (sum_le_sum_of_subset_of_nonneg hsub' fun _ _ _ => by positivity).trans
      (by norm_num [Finset.sum_range_succ])
  have hmiss : Nat.primesLE z \ S ⊆ (Nat.primesLE z).filter (· < 5) ∪ (l*h).primeFactors := by
    intro p hp
    obtain ⟨hps, hpn⟩ := mem_sdiff.mp hp
    by_cases hp5 : p < 5
    · exact mem_union_left _ (mem_filter.mpr ⟨hps, hp5⟩)
    · have hpdiv : p ∣ l*h := by
        by_contra hnd; exact hpn (mem_filter.mpr ⟨mem_filter.mpr ⟨hps, hnd⟩, le_of_not_gt hp5⟩)
      exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hps, hpdiv, by positivity⟩)
  have hunion : (∑ p ∈ (Nat.primesLE z).filter (· < 5) ∪ (l*h).primeFactors, (p : ℝ)⁻¹) ≤
      (∑ p ∈ (Nat.primesLE z).filter (· < 5), (p : ℝ)⁻¹) + ∑ p ∈ (l*h).primeFactors, (p : ℝ)⁻¹ := by
    have hsum := Finset.sum_union_inter (s₁ := (Nat.primesLE z).filter (· < 5))
      (s₂ := (l*h).primeFactors) (f := fun p : ℕ => (p : ℝ)⁻¹)
    have hnn : 0 ≤ ∑ p ∈ (Nat.primesLE z).filter (· < 5) ∩ (l*h).primeFactors, (p : ℝ)⁻¹ :=
      sum_nonneg fun _ _ => by positivity
    linarith only [hsum, hnn]
  have hrecip := reciprocal_primeFactors_sum_le (show 1 ≤ l*h by nlinarith)
  exact (sum_le_sum_of_subset_of_nonneg hmiss fun _ _ _ => by positivity).trans
    (hunion.trans (by linarith only [hsmall, hrecip]))

theorem retainedVariance_close (hM : MertensInput) {l : ℕ} (hl : 1 ≤ l) {c : ℝ} (hc : c ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, 2 ≤ scaleU N ∧
      ∀ h : ℕ, allowedShift c N h →
        scaleU N / 2 ≤ retainedVariance l h (scaleZ N) ∧
        |retainedVariance l h (scaleZ N) - scaleU N| ≤ A * scaleU N ^ (1 / 8 : ℝ) := by
  obtain ⟨M₀, Bm, hBm, hmert⟩ := hM.estimate
  let A := 26 + |M₀| + Bm + |log (log (l : ℝ) + 3)|
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  have hbig := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
    scaleU_tendsto).eventually_ge_atTop (2*A)
  filter_upwards [scaleZ_data, scaleZ_tendsto.eventually hmert, hbig] with N hs hm hhbig
  let u := scaleU N; let z := scaleZ N
  have hu : 16 ≤ u := hs.1
  have hu2 : 2 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  refine ⟨hu2, ?_⟩
  intro h ⟨hh, hhB⟩
  have hm' : |primeMass (Nat.primesLE z) - (log (log (z : ℝ)) + M₀)| ≤ Bm := by
    rw [← sub_sub, show Nat.primesLE z = primesTo (z : ℝ) by unfold primesTo; rw [Nat.floor_natCast]]
    exact hm.trans (div_le_self hBm.le hs.2.2.2.2.2.2.1)
  have hlog := hs.2.2.2.2.2.2.2.1
  have ha : |primeMass (Nat.primesLE z) - u| ≤ Bm + log u + 2 + |M₀| := by
    have ht := abs_sub_le (primeMass (Nat.primesLE z)) (log (log (z : ℝ)) + M₀) u
    have h2 := abs_add_le (log (log (z : ℝ)) - u) M₀
    rw [show log (log (z : ℝ)) + M₀ - u = (log (log (z : ℝ)) - u) + M₀ by ring] at ht
    linarith only [ht, h2, hm', hlog]
  have hgap := retainedVariance_gap (z := z) hl hh
  have hpadding := loglogPadding_le hl hh (by linarith : 1 ≤ u) hc hhB
  have hb := abs_sub_le (retainedVariance l h z) (primeMass (Nat.primesLE z)) u
  rw [abs_sub_comm (retainedVariance l h z) (primeMass (Nat.primesLE z))] at hb
  have hsmall : |retainedVariance l h z - u| ≤ A * u ^ (1 / 8 : ℝ) := by
    have hn : 1 ≤ u ^ (1 / 8 : ℝ) := one_le_rpow (by linarith only [hu]) (by norm_num)
    have hg := log_le_scale u (by linarith only [hu])
    have hconst : 0 ≤ A - 16 := by dsimp [A]; linarith [abs_nonneg M₀, abs_nonneg (log (log (l : ℝ) + 3)), hBm.le]
    have hc' := le_mul_of_one_le_right hconst hn
    have hab := le_abs_self (log (log (l : ℝ) + 3))
    dsimp only [A] at hc' ⊢
    linarith only [ha, hb, hgap, hpadding, hg, hc', hab,
      show (26 + |M₀| + Bm + |log (log (l : ℝ) + 3)| - 16) * u ^ (1/8 : ℝ) =
        (26 + |M₀| + Bm + |log (log (l : ℝ) + 3)|) * u ^ (1/8 : ℝ) - 16 * u ^ (1/8 : ℝ) by ring]
  have huBig : 2*A * u ^ (1 / 8 : ℝ) ≤ u := by
    have h := mul_le_mul_of_nonneg_right hhbig (rpow_nonneg hu0.le (1/8 : ℝ))
    change 2 * A * u ^ (1 / 8 : ℝ) ≤ u ^ (7 / 8 : ℝ) * u ^ (1 / 8 : ℝ) at h
    rwa [← rpow_add hu0, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, rpow_one] at h
  exact ⟨by linarith only [huBig, (abs_le.mp hsmall).1], hsmall⟩

theorem shiftedModel_bound (hM : MertensInput) {l : ℕ} (hl : 1 ≤ l) {c : ℝ} (hc : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, allowedShift c N h →
      ∀ (m₁ m₂ : PrimeCountMode) (k₁ k₂ : ℤ),
        let M := primeModel2D m₁ m₂ (shiftedPrimes (scaleZ N) l h)
        |M.real {(k₁,k₂)} - gaussian2D (scaleU N) k₁ k₂| ≤ C / scaleU N ^ (9 / 8 : ℝ) ∧
        M.real {(k₁,k₂)} ≤ (C+1) / scaleU N := by
  obtain ⟨A, hA, hclose⟩ := retainedVariance_close hM hl hc
  obtain ⟨K, hK, hllt⟩ := primeModel2D_allPrimes_llt
  let C := K * (2 : ℝ) ^ (3 / 2 : ℝ) + 12 * A
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hclose] with N ⟨hU2, hscale⟩ h hh m₁ m₂ k₁ k₂
  let u := scaleU N
  let w := retainedVariance l h (scaleZ N)
  obtain ⟨hhalf, hgap⟩ := hscale h hh
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have hw1 : 1 ≤ w := by dsimp [u, w] at *; linarith only [hU2, hhalf]
  intro M
  have hmod := hllt m₁ m₂ (shiftedPrimes (scaleZ N) l h) (shiftedPrimes_prime l h (scaleZ N))
  have hmod' : |M.real {(k₁,k₂)} - gaussian2D w k₁ k₂| ≤ K / w^(3 / 2 : ℝ) := hmod hw1 k₁ k₂
  have hpow : u ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) * w ^ (3 / 2 : ℝ) := by
    rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ w)]
    exact rpow_le_rpow hu0.le (by change u / 2 ≤ w at hhalf; linarith only [hhalf]) (by norm_num)
  have hone : K / w^(3 / 2 : ℝ) ≤ (K * 2 ^ (3 / 2 : ℝ)) / u ^ (9 / 8 : ℝ) := by
    rw [div_le_div_iff₀ (rpow_pos_of_pos (by linarith : 0 < w) _) (rpow_pos_of_pos hu0 _)]
    have he := rpow_le_rpow_of_exponent_le hu1 (by norm_num : (9 / 8 : ℝ) ≤ 3 / 2)
    exact (mul_le_mul_of_nonneg_left (he.trans hpow) hK.le).trans_eq (by ring)
  have htwo : 12 * |w-u| / u ^ (3 / 2 : ℝ) ≤ (12*A) / u ^ (9 / 8 : ℝ) := by
    have hg : |w-u| ≤ A * u ^ (1 / 8 : ℝ) := hgap
    calc
      _ ≤ 12 * (A * u ^ (1 / 8 : ℝ)) / u ^ (3 / 2 : ℝ) := by gcongr
      _ ≤ (12*A) / u ^ (9 / 8 : ℝ) := by
        rw [div_le_div_iff₀ (rpow_pos_of_pos hu0 _) (rpow_pos_of_pos hu0 _)]
        have he : u ^ (1 / 8 : ℝ) * u ^ (9 / 8 : ℝ) ≤ u ^ (3 / 2 : ℝ) := by
          rw [← rpow_add hu0]
          exact rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 12 * A)]
  have htotal : |M.real {(k₁,k₂)} - gaussian2D u k₁ k₂| ≤ C / u ^ (9 / 8 : ℝ) := by
    exact (abs_sub_le _ (gaussian2D w k₁ k₂) _).trans
      ((add_le_add (hmod'.trans hone) ((gaussian2D_var_V hu1 hhalf k₁ k₂).trans htwo)).trans_eq (by dsimp [C]; ring))
  refine ⟨htotal, ?_⟩
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hp : u ≤ u ^ (9 / 8 : ℝ) := by
    nth_rw 1 [← rpow_one u]
    exact rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have hbound := div_le_div_of_nonneg_left hC hu0 hp
  have hGauss := gaussian2D_le_inv hu0 k₁ k₂
  linarith only [(abs_le.mp htotal).2, hbound, hGauss, show (C+1)/u = C/u + 1/u by ring]

end ElliottItem4
