import Item4.Prefix
import ElliottCommunity108Glue

noncomputable section

namespace ElliottItem4

open AllScalesEPSElliott ElliottCommunity108 ElliottCommunity108.Glue Finset Real
open scoped Classical

set_option autoImplicit false
set_option Elab.async false

def valuationBudget (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 3 / 2)

theorem valuationBudget_le {q : ℕ} (hq : 1 ≤ q) :
    valuationBudget q ≤ exp 6 * (log q + 2) ^ 2 := by
  have hre (p : ℕ) (hp : p ∈ q.primeFactors) : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hloc (p : ℕ) (hp : p ∈ q.primeFactors) :
      ((p : ℝ) - 1) / ((p : ℝ) - 3 / 2) ≤ exp (2 / (p : ℝ)) := by
    have htwo := hre p hp
    have hp0 : 0 < (p : ℝ) := by linarith
    have hp32 : 0 < (p : ℝ) - 3 / 2 := by linarith
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ hp32]
    field_simp [hp0.ne']
    nlinarith only [htwo]
  have hb : valuationBudget q ≤ exp (2 * ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹) := by
    unfold valuationBudget
    rw [mul_sum, Real.exp_sum]
    exact prod_le_prod₀ (fun p hp => by
      have := hre p hp
      exact div_nonneg (by linarith) (by linarith))
      (fun p hp => by simpa only [div_eq_mul_inv] using hloc p hp)
  have hlog0 : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
  refine hb.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left (reciprocal_primeFactors_sum_le hq) (by norm_num))).trans_eq ?_)
  rw [show (2 : ℝ) * (log (log (q : ℝ) + 2) + 3) = 6 + log (log (q : ℝ) + 2) * 2 by ring,
    exp_add, exp_mul, exp_log (by linarith)]
  norm_num

private theorem primeBand_mono (mode : PrimeCountMode) {S T : Finset ℕ} (hST : S ⊆ T) (n : ℕ) :
    primeBandCount mode S n ≤ primeBandCount mode T n := by
  exact sum_le_sum_of_subset hST

theorem retained_defect_le {l h z t : ℕ} (ht : 0 < t) (hz : 1 < z) (hlh : 0 < l * h)
    (m : PrimeCountMode) :
    let B := primeBandCount m (shiftedPrimes z l h) t
    B ≤ primeCountVal m t ∧
      (primeCountVal m t : ℝ) - B ≤
        (primeBandCount .total (l * h).primeFactors t : ℝ) + log t / log z := by
  let R := shiftedPrimes z l h
  let S := Nat.primesLE z
  have hsub : R ⊆ S := fun _ hp => (mem_filter.mp hp).1
  have hsplit : primeBandCount m S t = primeBandCount m R t + primeBandCount m (S \ R) t := by
    dsimp only [primeBandCount]
    rw [add_comm, sum_sdiff hsub]
  have hmiss : S \ R ⊆ (l*h).primeFactors := by
    intro p hp
    obtain ⟨hps, hpn⟩ := mem_sdiff.mp hp
    have hp' : p ∣ l * h := by
      by_contra hn
      exact hpn (mem_filter.mpr ⟨hps, hn⟩)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hps, hp', hlh.ne'⟩
  have hmiss_le : primeBandCount m (S \ R) t ≤ primeBandCount .total (l*h).primeFactors t := by
    apply (primeBand_mono m hmiss t).trans
    apply sum_le_sum
    intro p _
    cases m <;> simp only [modeMultiplicity]
    · exact le_rfl
    · split <;> omega
  have htr := modeCount_truncation ht hz m
  have hm : modeCount m t = primeCountVal m t := by cases m <;> rfl
  change primeBandCount m S t ≤ modeCount m t ∧
    (modeCount m t : ℝ) - primeBandCount m S t ≤ log t / log z at htr
  rw [hm] at htr
  change primeBandCount m R t ≤ primeCountVal m t ∧ _
  refine ⟨(primeBand_mono m hsub t).trans htr.1, ?_⟩
  have hcast : (primeBandCount m S t : ℝ) =
      (primeBandCount m R t : ℝ) + primeBandCount m (S \ R) t := by exact_mod_cast hsplit
  have hmiss_real : (primeBandCount m (S \ R) t : ℝ) ≤ primeBandCount .total (l*h).primeFactors t := by
    exact_mod_cast hmiss_le
  linarith only [htr.2, hcast, hmiss_real]

private theorem prefix_markov (V : primeValuationMoment) (N l h : ℕ) (a : ℝ) :
    let J := (Icc 1 (3*N)).filter fun t => a < (primeBandCount .total (l*h).primeFactors t : ℝ)
    (J.card : ℝ) ≤ (3 * (N : ℝ)) * valuationBudget (l*h) / (3/2 : ℝ) ^ a := by
  intro J
  let f (t : ℕ) : ℝ := (3/2 : ℝ) ^ primeBandCount .total (l*h).primeFactors t
  have hpos : 0 < (3/2 : ℝ) ^ a := rpow_pos_of_pos (by norm_num) _
  apply (le_div_iff₀ hpos).mpr
  calc
    (J.card : ℝ) * (3/2 : ℝ) ^ a = ∑ t ∈ J, (3/2 : ℝ) ^ a := by simp
    _ ≤ ∑ t ∈ J, f t := by
      apply sum_le_sum
      intro t ht
      have h := (mem_filter.mp ht).2
      dsimp [f]
      rw [← Real.rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by norm_num) h.le
    _ ≤ ∑ t ∈ Icc 1 (3*N), f t :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp [f]; positivity)
    _ ≤ (3 * (N : ℝ)) * valuationBudget (l*h) := by simpa [f, valuationBudget] using sourceV V N l h

/-- Bad sample mass obtained from the actual V moment, with both endpoints charged. -/
theorem retainedPair_bad_mass (V : primeValuationMoment) {N z l h : ℕ} {b : ℤ}
    (hN : 0 < N) (hz : 1 < z) (hl : 0 < l) (hh : 0 < h) (hhN : h ≤ N)
    (a d : ℝ) (hd : a + log (3 * (N : ℝ)) / log z ≤ d) (m₁ m₂ : PrimeCountMode) :
    let I := shiftedI N l b
    let A := retainedPair z l h m₁ m₂
    let Z := fullPair h m₁ m₂
    ((l : ℝ) / N) * ((I.filter fun n =>
      d < |(((Z n).1 - (A n).1 : ℤ) : ℝ)| ∨ d < |(((Z n).2 - (A n).2 : ℤ) : ℝ)|).card : ℝ) ≤
      6 * (l : ℝ) * valuationBudget (l*h) / (3/2 : ℝ) ^ a := by
  intro I A Z
  let J := (Icc 1 (3*N)).filter fun t => a < (primeBandCount .total (l*h).primeFactors t : ℝ)
  let I₁ := I.filter fun n => a < (primeBandCount .total (l*h).primeFactors n : ℝ)
  let I₂ := I.filter fun n => a < (primeBandCount .total (l*h).primeFactors (n+h) : ℝ)
  let bad := I.filter fun n => d < |(((Z n).1 - (A n).1 : ℤ) : ℝ)| ∨ d < |(((Z n).2 - (A n).2 : ℤ) : ℝ)|
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq : 0 < l * h := Nat.mul_pos hl hh
  have hlogz : 0 < log (z : ℝ) := log_pos (by exact_mod_cast hz)
  have bounds (n : ℕ) (hn : n ∈ I) : 1 ≤ n ∧ n + h ≤ 3*N := by
    have h := mem_Ico.mp (mem_filter.mp hn).1
    omega
  have hbad : bad ⊆ I₁ ∪ I₂ := by
    intro n hn
    obtain ⟨hni, hb⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn3⟩ := bounds n hni
    have hn1' : 0 < n := by omega
    have hnh1 : 0 < n + h := by omega
    dsimp only [Z, A] at hb
    rw [retained_coordinates hn1' m₁ m₂] at hb
    simp only [fullPair, Int.cast_sub, Int.cast_natCast] at hb
    have tail (t : ℕ) (ht : 0 < t) (htN : t ≤ 3*N) (m : PrimeCountMode) :
        d < |(primeCountVal m t : ℝ) - primeBandCount m (shiftedPrimes z l h) t| →
          a < (primeBandCount .total (l*h).primeFactors t : ℝ) := by
      have htD := retained_defect_le ht hz hq m
      have ht0 : 0 < (t : ℝ) := by exact_mod_cast ht
      have htNreal : (t : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast htN
      have hlog := div_le_div_of_nonneg_right (log_le_log ht0 htNreal) hlogz.le
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htD.1 :
        (primeBandCount m (shiftedPrimes z l h) t : ℝ) ≤ primeCountVal m t))]
      intro hb
      linarith only [hb, htD.2, hlog, hd]
    rcases hb with hb | hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hni, tail n hn1' (by omega) m₁ hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hni, tail (n+h) hnh1 hn3 m₂ hb⟩)
  have hI₁ : I₁ ⊆ J := by
    intro n hn
    obtain ⟨hni, hn⟩ := mem_filter.mp hn
    have := bounds n hni
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hn⟩
  have hI₂ : I₂.image (fun n => n+h) ⊆ J := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    obtain ⟨hni, hn⟩ := mem_filter.mp hn
    have := bounds n hni
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hn⟩
  have hcard₁ := card_le_card hI₁
  have hcard₂ := card_le_card hI₂
  rw [card_image_of_injective I₂ (fun _ _ he => Nat.add_right_cancel he)] at hcard₂
  have hcard : bad.card ≤ 2 * J.card :=
    (card_le_card hbad).trans ((card_union_le ..).trans (by omega))
  change ((l : ℝ) / N) * (bad.card : ℝ) ≤ _
  have hcardr : (bad.card : ℝ) ≤ 2 * (J.card : ℝ) := by exact_mod_cast hcard
  have hVbound := prefix_markov V N l h a
  calc
    _ ≤ ((l : ℝ) / N) * (2 * (J.card : ℝ)) := by gcongr
    _ ≤ ((l : ℝ) / N) * (2 * ((3 * (N : ℝ)) * valuationBudget (l*h) / (3/2 : ℝ) ^ a)) := by gcongr
    _ = _ := by field_simp [hN'.ne'] <;> ring

end ElliottItem4
