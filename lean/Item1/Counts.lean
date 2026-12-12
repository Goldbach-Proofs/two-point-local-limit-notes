import AllScalesEPSElliott.LowFrequency.TauArithmeticSmoothedCount

set_option autoImplicit false
set_option Elab.async false

namespace ElliottItem1

open AllScalesEPSElliott Finset Filter Real
open scoped Classical

noncomputable section

def prefixCount (P : ℕ → Prop) (X : ℝ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter P).card

def dyadicCount (P : ℕ → Prop) (N : ℕ) : ℕ :=
  ((Ico N (2 * N)).filter P).card

def oddMark (a b : ℕ) (q : ℕ × ℕ) : Prop :=
  b * oddPart (tau q.2) = a * oddPart (tau q.1)

def ratioEvent (a b : ℕ) (m : ℤ) (n : ℕ) : Prop :=
  (tau (n + 1) : ℚ) / (tau n : ℚ) = (2 : ℚ)^m * (a : ℚ) / (b : ℚ)

def ratioClasses (a b w : ℕ) (T H : ℝ) : Finset (ℕ × ℕ) :=
  (tauRetainedPairs w T H).filter (oddMark a b)

theorem ratioClass_admissible {a b w : ℕ} {T H : ℝ} {j : ℕ × ℕ}
    (hj : j ∈ ratioClasses a b w T H) : admissibleSmoothPair w j :=
  (tauRetainedPairs_class (mem_filter.mp hj).1).1

theorem ratioClass_bounds {a b w : ℕ} {T H : ℝ} {j : ℕ × ℕ}
    (hj : j ∈ ratioClasses a b w T H) :
    (j.1 : ℝ) ≤ T ∧ (j.2 : ℝ) ≤ T ∧ (tau j.1 : ℝ) ≤ H ∧ (tau j.2 : ℝ) ≤ H := by
  have h := (mem_filter.mp hj).1
  simp only [tauRetainedPairs, mem_filter, mem_product, mem_Icc] at h
  have hT : 0 ≤ T := by
    rcases Nat.floor_pos.mp (h.1.1.1.trans h.1.1.2) with hh | hh <;> linarith
  exact ⟨(Nat.cast_le.mpr h.1.1.2).trans (Nat.floor_le hT),
    (Nat.cast_le.mpr h.1.2.2).trans (Nat.floor_le hT), h.2.2.1, h.2.2.2⟩

theorem ratioClass_card {a b w : ℕ} {T H : ℝ} (hT : 0 ≤ T) :
    ((ratioClasses a b w T H).card : ℝ) ≤ T^2 := by
  have h : (ratioClasses a b w T H).card ≤ ⌊T⌋₊ ^ 2 := by
    apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
    unfold tauRetainedPairs
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    simp [Nat.card_Icc, pow_two]
  have h' : ((ratioClasses a b w T H).card : ℝ) ≤ (⌊T⌋₊ : ℝ)^2 := by exact_mod_cast h
  exact h'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hT) 2)

theorem divisorCount_ne_zero {n : ℕ} (hn : n ≠ 0) : tau n ≠ 0 :=
  (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩).ne'

theorem oddPart_mul (n k : ℕ) : oddPart (n*k) = oddPart n * oddPart k :=
  Nat.ordCompl_mul n k 2

theorem oddPart_pow_two_mul (n k : ℕ) : oddPart (2^k*n) = oddPart n :=
  Nat.ordCompl_self_pow_mul n k Nat.prime_two

private theorem two_not_dvd_of_odd {n : ℕ} (h : Odd n) : ¬2 ∣ n := by
  obtain ⟨j, hj⟩ := h
  omega

theorem oddPart_of_odd {n : ℕ} (hn : Odd n) : oddPart n = n := by
  change n / (2^n.factorization 2) = n
  have hh := Nat.factorization_eq_zero_of_not_dvd (two_not_dvd_of_odd hn)
  simp [hh]

theorem oddPart_ne_zero {n : ℕ} (hn : n ≠ 0) : oddPart n ≠ 0 :=
  (Nat.ordCompl_pos 2 hn).ne'

private theorem ratio_cross_iff {A B a b : ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : Odd a) (hb : Odd b) (m : ℤ) :
    (B : ℚ) / (A : ℚ) = (2 : ℚ)^m * (a : ℚ) / (b : ℚ) ↔
      b * oddPart B = a * oddPart A ∧ (B.factorization 2 : ℤ) - A.factorization 2 = m := by
  have ha0 : a ≠ 0 := fun h => two_not_dvd_of_odd ha (h ▸ dvd_zero 2)
  have hb0 : b ≠ 0 := fun h => two_not_dvd_of_odd hb (h ▸ dvd_zero 2)
  have hav : a.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (two_not_dvd_of_odd ha)
  have hbv : b.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (two_not_dvd_of_odd hb)
  have he : m = (m.toNat : ℤ) - ((-m).toNat : ℤ) := by omega
  have hpow : (2 : ℚ)^m = (2 : ℚ)^m.toNat / (2 : ℚ)^(-m).toNat := by
    conv_lhs => rw [he]
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
  have equiv : (B : ℚ) / (A : ℚ) = (2 : ℚ)^m * (a : ℚ) / (b : ℚ) ↔
      (b*B)*2^(-m).toNat = (a*A)*2^m.toNat := by
    rw [hpow]
    have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    constructor <;> intro h
    · have h' : (b : ℚ)*B*2^(-m).toNat = (a : ℚ)*A*2^m.toNat := by
        field_simp at h
        linear_combination h
      exact_mod_cast h'
    · have h' : (b : ℚ)*B*2^(-m).toNat = (a : ℚ)*A*2^m.toNat := by exact_mod_cast h
      field_simp
      linear_combination h'
  rw [equiv]
  constructor
  · intro h
    have hv := congrArg (fun n : ℕ => n.factorization 2) h
    simp only [Nat.factorization_mul (mul_ne_zero hb0 hB) (pow_ne_zero _ (by decide : 2 ≠ 0)),
      Nat.factorization_mul (mul_ne_zero ha0 hA) (pow_ne_zero _ (by decide : 2 ≠ 0)),
      Nat.factorization_mul hb0 hB, Nat.factorization_mul ha0 hA, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, hav, hbv, zero_add] at hv
    refine ⟨?_, by omega⟩
    have ho := congrArg oddPart h
    rw [mul_comm (b*B), mul_comm (a*A), oddPart_pow_two_mul, oddPart_pow_two_mul,
      oddPart_mul, oddPart_mul, oddPart_of_odd ha, oddPart_of_odd hb] at ho
    exact ho
  · rintro ⟨ho, hv⟩
    have h2 : B.factorization 2 + (-m).toNat = A.factorization 2 + m.toNat := by omega
    have split (x d : ℕ) (k : ℕ) : (d*x)*2^k = 2^(x.factorization 2+k)*(d*oddPart x) := by
      calc
        _ = (d * (2^x.factorization 2 * oddPart x)) * 2^k := by
          rw [show 2^x.factorization 2 * oddPart x = x from Nat.ordProj_mul_ordCompl_eq_self x 2]
        _ = _ := by rw [pow_add]; ac_rfl
    rw [split B, split A, h2, ho]

theorem oddMark_smooth {a b w n : ℕ} (hn : n ≠ 0)
    (h0 : Squarefree (roughPart w n)) (h1 : Squarefree (roughPart w (n + 1))) :
    oddMark a b (n, n + 1) ↔ oddMark a b (dyadicSmoothPair w n) := by
  unfold oddMark dyadicSmoothPair
  simp only
  rw [tau_smooth_rough_squarefree hn h0, tau_smooth_rough_squarefree (Nat.succ_ne_zero n) h1,
    mul_comm (tau (smoothPart w n)), mul_comm (tau (smoothPart w (n+1))),
    oddPart_pow_two_mul, oddPart_pow_two_mul]

theorem ratioEvent_smooth {a b w n : ℕ} (ha : Odd a) (hb : Odd b) (hn : n ≠ 0)
    (h0 : Squarefree (roughPart w n)) (h1 : Squarefree (roughPart w (n + 1))) (m : ℤ) :
    ratioEvent a b m n ↔ oddMark a b (dyadicSmoothPair w n) ∧
      tauRoughDifference w n = m + tauClassShift (dyadicSmoothPair w n) := by
  rw [ratioEvent, ratio_cross_iff (divisorCount_ne_zero hn)
    (divisorCount_ne_zero (Nat.succ_ne_zero n)) ha hb]
  change (oddMark a b (n,n+1) ∧ _) ↔ _
  rw [oddMark_smooth hn h0 h1]
  have val (t : ℕ) (ht : t ≠ 0) (hs : Squarefree (roughPart w t)) :
      (tau t).factorization 2 = (tau (smoothPart w t)).factorization 2 + bigOmegaAbove w t := by
    rw [tau_smooth_rough_squarefree ht hs,
      Nat.factorization_mul (divisorCount_ne_zero (ne_zero_of_dvd_ne_zero ht (smoothPart_dvd _ _)))
        (pow_ne_zero _ (by decide : 2 ≠ 0)), Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two]
  rw [val n hn h0, val (n+1) (Nat.succ_ne_zero n) h1]
  simp only [Nat.cast_add, tauRoughDifference, tauClassShift, dyadicSmoothPair]
  constructor <;> rintro ⟨H, hv⟩ <;> exact ⟨H, by omega⟩

end
end ElliottItem1
