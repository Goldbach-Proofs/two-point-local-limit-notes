import Item1.Scales
import CommunityInputs122
import ElliottCommunity108Glue

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace ElliottItem1

open AllScalesEPSElliott ElliottCommunity108.Glue MeasureTheory Finset Filter Real
open scoped Classical SchwartzMap FourierTransform

noncomputable section

-- Displacement identities from the private helpers in pinned TauArithmeticSmoothing.
private theorem band_count {w z : ℕ} (n : ℕ) :
    primeBandCount .total (z.primesLE \ w.primesLE) n = bigOmegaBand w z n := by
  let S := n.primeFactors.filter (fun p => w < p ∧ p ≤ z)
  have hs : S ⊆ z.primesLE \ w.primesLE := by
    intro p hp
    obtain ⟨hp,hw,hz⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hz,Nat.prime_of_mem_primeFactors hp⟩,
      fun h => hw.not_ge (Nat.mem_primesLE.mp h).1⟩
  apply (sum_subset hs (fun p hp hnot => ?_)).symm
  apply Finsupp.notMem_support_iff.mp
  intro h
  obtain ⟨hz,hw⟩ := mem_sdiff.mp hp
  exact hnot (mem_filter.mpr ⟨h,lt_of_not_ge (fun hle =>
    hw (Nat.mem_primesLE.mpr ⟨hle,Nat.prime_of_mem_primeFactors h⟩)),(Nat.mem_primesLE.mp hz).1⟩)

private theorem rough_difference_error {w z n : ℕ} (hwz : w ≤ z) (hz : 1 < z) (hn : 0 < n) :
    |(tauRoughDifference w n : ℝ) - (primeBandDifference .total (z.primesLE \ w.primesLE) n : ℝ)| ≤
      log ((n:ℝ)+1)/log z := by
  have h₀ := bigOmegaAbove_log_bound hz hn.ne'
  have h₁ := bigOmegaAbove_log_bound hz (Nat.succ_ne_zero n)
  have hlt := log_le_log (by exact_mod_cast hn : (0:ℝ)<n) (by linarith : (n:ℝ)≤n+1)
  have h₂ := h₀.trans (div_le_div_of_nonneg_right hlt (log_nonneg (by exact_mod_cast hz.le)))
  rw [tauRoughDifference, primeBandDifference, band_count, band_count,
    bigOmegaAbove_band_add hwz (Nat.succ_ne_zero n), bigOmegaAbove_band_add hwz hn.ne']
  push_cast at h₁ ⊢
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) (bigOmegaAbove z n),
    Nat.cast_nonneg (α:=ℝ) (bigOmegaAbove z (n+1))]


private theorem exponential_band_budget {c : ℝ} (hc : 0 < c) :
    ∀ᶠ U : ℝ in atTop, let v := U^(1/16:ℝ); exp (-c*v) ≤ 1/v^10 := by
  have hv := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)
  have he := ((tendsto_exp_mul_div_rpow_atTop 10 c hc).comp hv).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (1:ℝ),he] with U hu he v
  have hv0 : 0 < v := rpow_pos_of_pos (zero_lt_one.trans_le hu) _
  change 1 ≤ exp (c*v)/v^(10:ℝ) at he
  rw [rpow_ofNat,le_div_iff₀ (pow_pos hv0 _),one_mul] at he
  rw [neg_mul,exp_neg,one_div]
  exact inv_anti₀ (pow_pos hv0 _) he

private theorem count_only_test (N z w : ℕ) (S : Finset (ℕ × ℕ)) (E : ℝ)
    (h : markedBandInput N z w S E) :
    |(dyadicCount (fun n => dyadicSmoothPair w n ∈ S) N : ℝ) -
          N*(∑ j ∈ S,smoothPairModelMass w j)| ≤ E := by
  let M := primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p:ℕ))
  let _ : IsProbabilityMeasure M := bandSum_probability .total _ (fun p hp =>
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have ht := h (fun _ _ => (1:ℂ)) 1 (by norm_num) (fun _ _ _ => by simp)
  have hsum (n : ℕ) :
      (∑ i ∈ S, if dyadicSmoothPair w n = i then (1:ℂ) else 0) =
        if dyadicSmoothPair w n ∈ S then (1:ℂ) else 0 := by
    simp
  simp only [hsum, integral_const, probReal_univ, one_smul, mul_one, one_mul] at ht
  rw [sum_boole] at ht
  have hcount (q : DecidablePred (fun n => dyadicSmoothPair w n ∈ S)) :
      (@Finset.filter _ (fun n => dyadicSmoothPair w n ∈ S) q (Ico N (2*N))).card =
        dyadicCount (fun n => dyadicSmoothPair w n ∈ S) N := by
    unfold dyadicCount
    apply congrArg Finset.card
    ext n
    simp
  rw [hcount] at ht
  have heq : (N:ℂ) * (∑ j ∈ S, (smoothPairModelMass w j:ℂ)) =
      (((N:ℝ) * (∑ j ∈ S, smoothPairModelMass w j):ℝ):ℂ) := by push_cast; rfl
  rw [heq, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
  exact ht

private theorem kernel_size_bound (η : 𝓢(ℝ,ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ j : ℤ, ‖smoothingKernel η R j‖ ≤ A/R := by
  let A := SchwartzMap.seminorm ℝ 0 0 (𝓕 η)
  refine ⟨A,apply_nonneg _ _,?_⟩
  intro R hR j
  have hR0 := zero_lt_one.trans_le hR
  rw [smoothingKernel,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0,
    mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ _ _) hR0.le

private theorem band_cost (N v R d E Q K P : ℝ) (hv : 0 < v) (hR : 0 < R)
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hE : 0 ≤ E) (hQ : Q = v^10)
    (hd : d/R ≤ 4/v^2) (hd1 : d/R ≤ 1) (hbudget : E/R ≤ K*N/Q) :
    (d/R)*(N*(P/v^8)*4 + E/R) ≤ (16*P+K)*N/Q := by
  have hpow : (4/v^2)*(N*(P/v^8)*4) = 16*P*N/Q := by
    rw [hQ]
    field_simp [hv.ne']
    <;> ring
  rw [mul_add,add_mul,add_div,← hpow]
  exact add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
    ((mul_le_of_le_one_left (div_nonneg hE hR.le) hd1).trans hbudget)

theorem low_frequency_and_mark_mass (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput)
    (hM : MertensInput) (η : 𝓢(ℝ,ℂ)) (h0 : η 0 = 1)
    (hoff : ∀ x : ℝ, 2 < |x| → η x = 0) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let U := log (log N); let R := U^(1/4:ℝ); let w := ⌊U⌋₊
      ∀ S : Finset (ℕ × ℕ), (∀ j ∈ S, admissibleSmoothPair w j) →
        (∀ t : ℕ × ℕ → ℤ,
          ‖(∑ n ∈ Ico N (2*N), if dyadicSmoothPair w n ∈ S then
              smoothingKernel η R ((tauRoughDifference w n - t (dyadicSmoothPair w n) : ℤ) : ℝ) else 0) -
            (N:ℂ) * ∑ j ∈ S, (smoothPairModelMass w j : ℂ)*(latticeGaussianMass U (t j):ℂ)‖
            ≤ C*N/U^(5/8:ℝ)) ∧
        |(dyadicCount (fun n => dyadicSmoothPair w n ∈ S) N : ℝ) -
            N*(∑ j ∈ S,smoothPairModelMass w j)| ≤ C*N/U^(5/8:ℝ) := by
  obtain ⟨K,hK,c,hc,htest⟩ := markedBand_from_source hF hT
  obtain ⟨G,hG,hgauss⟩ := modelBand_from_source hM η h0 hoff
  obtain ⟨P,hP,hatom⟩ := band_atoms_at_top hM
  obtain ⟨A,hA,hsize⟩ := kernel_size_bound η
  obtain ⟨B,hB,hpert⟩ := smoothingKernel_perturb η
  refine ⟨G+A*K+B*(16*P+K)+K,by positivity,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  filter_upwards [hnat.eventually hgauss,hatom,band_scale_at_top,
    hut.eventually (exponential_band_budget hc),hut.eventually tau_class_budget_scales,
    hut.eventually_ge_atTop (1:ℝ)]
    with N hGaussian hp hs he hb hU
  intro U R w S hS
  let v := U^(1/16:ℝ)
  let z := ⌊lowPrimeCutoff N U⌋₊
  let d := log (2*(N:ℝ))/log z
  let E := K*(N:ℝ)*exp (-c*v)
  let Q := U^(5/8:ℝ)
  let band := z.primesLE \ w.primesLE
  let M := primeModelSum .total (fun p : band => (p:ℕ))
  change 1 ≤ U at hU
  have hu := zero_lt_one.trans_le hU
  have hv : 8 ≤ v := hs.v_large
  have hv0 : 0 < v := by linarith
  have hvQ : Q = v^10 := by
    change U^(5/8:ℝ) = _
    rw [← rpow_mul_natCast hu.le]
    norm_num
  have hR : 1 ≤ R := hs.r_large
  have hR0 := zero_lt_one.trans_le hR
  have hNz : (2:ℝ) ≤ N := by exact_mod_cast hs.n_large
  have hN0 : 1 < (N:ℝ) := by linarith
  have hz : 1 < z := hs.z_large
  have hd0 : 0 ≤ d := div_nonneg (log_nonneg (by linarith)) (log_nonneg (by exact_mod_cast hz.le))
  have hdR : d/R ≤ 4/v^2 := by
    change log (2*(N:ℝ))/log z/R ≤ _
    rw [div_div]
    exact hs.shift_ratio
  have hd1 : d/R ≤ 1 := hdR.trans ((div_le_one (sq_pos_of_pos hv0)).mpr (by nlinarith only [hv,sq_nonneg (v-2)]))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have he' : E ≤ K*N/Q := by
    calc
      _ ≤ (K*N)*(1/v^10) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by rw [hvQ]; ring
  have hx : sqrt (N:ℝ)/2 ≤ N := by
    nlinarith only [sq_sqrt (Nat.cast_nonneg N), hNz, sq_nonneg (sqrt (N:ℝ)-1)]
  have hmod (t : ℤ) : ‖smoothedPointMass M η R t - (latticeGaussianMass U t : ℂ)‖ ≤ G*R/U := by
    have h' := hGaussian N hx le_rfl w (Nat.floor_le hu.le) .total t
    have hband : modelPrimeBand w (lowPrimeCutoff N U) = band := by simp [modelPrimeBand,primesTo,band,z]
    change ‖smoothedPointMass (primeModelSum .total (fun p : modelPrimeBand w (lowPrimeCutoff N U) => (p:ℕ))) η R t -
      (latticeGaussianMass U t : ℂ)‖ ≤ G*R/U at h'
    rwa [hband] at h'
  have hshift (n : ℕ) (hn : n ∈ Ico N (2*N)) :
      |((tauRoughDifference w n - primeBandDifference .total band n : ℤ):ℝ)| ≤ d := by
    have h := mem_Ico.mp hn
    have hn0 : 0 < n := (by omega : 0 < N).trans_le h.1
    have hlog : log ((n:ℝ)+1) ≤ log (2*(N:ℝ)) :=
      log_le_log (by positivity) (by exact_mod_cast (show n+1 ≤ 2*N by omega))
    simpa only [Int.cast_sub] using
      (rough_difference_error hs.w_small hz hn0).trans
        (div_le_div_of_nonneg_right hlog (log_nonneg (by exact_mod_cast hz.le)))
  have htest' : markedBandInput N z w S E :=
    htest hN0 hv hs.v_small hs.z_large hs.z_small hs.w_small S hS
  refine ⟨?_,?_⟩
  · intro t
    have hlow := sourceB Integration122.acceptedB N z w S hS η U R d E (P/v^8) A B (G*R/U)
      hR hd0 ((div_le_one hR0).mp hd1) hE (by positivity) hA hB (by positivity)
      (hsize hR) (fun i e he => by
        simpa only [Int.cast_add,abs_div,abs_of_pos hR0] using
          hpert hR0 i (e:ℝ) (by rwa [abs_div,abs_of_pos hR0,div_le_one hR0]))
      htest' (fun n hn _ => hshift n hn) t hp hmod
    apply hlow.trans
    have hRbudget : R/U ≤ 1/Q := hb.2.2.2.1
    have h₁ : (N:ℝ)*(G*R/U) ≤ G*N/Q := by
      have h := mul_le_mul_of_nonneg_left hRbudget (show 0 ≤ G*(N:ℝ) by positivity)
      linarith only [h,show (N:ℝ)*(G*R/U)=G*N*(R/U) by ring,show G*N*(1/Q)=G*N/Q by ring]
    have hdiv : E/R ≤ K*N/Q := (div_le_self hE hR).trans he'
    have h₂ : (A/R)*E ≤ A*K*N/Q := by
      rw [div_mul_eq_mul_div]
      exact (div_le_self (mul_nonneg hA hE) hR).trans
        (by simpa only [mul_div_assoc',mul_assoc] using mul_le_mul_of_nonneg_left he' hA)
    have h₃ := band_cost (N:ℝ) v R d E Q K P hv0 hR0 (Nat.cast_nonneg N) hP.le hE hvQ hdR hd1 hdiv
    have h₄ := mul_le_mul_of_nonneg_left h₃ hB
    have h₅ : 0 ≤ K*N/Q := by positivity
    linarith only [h₁,h₂,h₄,h₅,show (G+A*K+B*(16*P+K)+K)*N/Q =
      G*N/Q + A*K*N/Q + B*((16*P+K)*N/Q) + K*N/Q by ring]
  · have hcoef : K ≤ G+A*K+B*(16*P+K)+K := le_add_of_nonneg_left (by positivity)
    exact (count_only_test N z w S E htest').trans (he'.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N))
        (by positivity)))

end
end ElliottItem1
