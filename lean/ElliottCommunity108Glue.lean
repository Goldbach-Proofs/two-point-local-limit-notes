import ElliottCommunity108
import AllScalesEPSElliott.LowFrequency.TauArithmeticPhase
import AllScalesEPSElliott.LowFrequency.TauArithmeticSmoothing
import AllScalesEPSElliott.Assembly.FourierAssembly
import AllScalesEPSElliott.Applications.Joint2DUnsmoothing
import AllScalesEPSElliott.Applications.ShiftedSmoothPairTransfer

namespace ElliottCommunity108.Glue

open AllScalesEPSElliott Finset MeasureTheory Filter Real
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- The public compact-torus kernel, in the notation of the source repository. -/
def torusKernel (η : ℝ → ℂ) (R : ℝ) (k : ℤ) : ℂ :=
  intervalIntegral (fun α : ℝ => η (R*α) * additiveChar α k)
    (-(1/2) : ℝ) (1/2) volume

theorem torusKernel_eq (η : 𝓢(ℝ,ℂ)) (heven : Function.Even (η : ℝ → ℂ))
    (hoff : ∀ x : ℝ, 2 < |x| → η x = 0) {R : ℝ} (hR : 4 < R) (k : ℤ) :
    torusKernel η R k = smoothingKernel η R k := by
  have hp : 0 < R := by linarith
  unfold torusKernel
  rw [intervalIntegral.integral_of_le (by norm_num : (-(1/2) : ℝ) ≤ 1/2)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [smoothingKernel_eq_angular]
    simpa only [additiveChar, mul_right_comm (2 * Real.pi)] using
      (fourier_cutoff_integral η heven hp k)
  · intro a ha
    have hab : 1/2 ≤ |a| := by
      change ¬(-(1/2:ℝ) < a ∧ a ≤ 1/2) at ha
      rcases le_or_gt a (-(1/2):ℝ) with h|h
      · linarith only [neg_le_abs a,h]
      · have ht : 1/2 < a := lt_of_not_ge (fun h' => ha ⟨h,h'⟩)
        linarith only [ht,le_abs_self a]
    rw [hoff _ (by rw [abs_mul, abs_of_pos hp]; nlinarith only [mul_le_mul_of_nonneg_left hab hp.le,hR]), zero_mul]

theorem sourceF (task : markedClassUnsmoothing) {N w : ℕ} {R H E C : ℝ}
    (η : 𝓢(ℝ,ℂ)) (heven : Function.Even (η : ℝ → ℂ))
    (hoff : ∀ x : ℝ, 2 < |x| → η x = 0) (hone : ∀ x : ℝ, |x| ≤ 1 → η x = 1)
    (hCη : ∀ x : ℝ, ‖1 - η x‖ ≤ C)
    (hN : 1 < N) (hw : 1 ≤ w) (hR : 4 < R) (hH : 1 ≤ H)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hAP : tauProgressionEstimate N w R E)
    (S : Finset (ℕ × ℕ)) (t : ℕ × ℕ → ℤ)
    (hadm : ∀ q ∈ S, admissibleSmoothPair w q)
    (hsize : ∀ q ∈ S, (q.1 : ℝ) ≤ exp R ∧ (q.2 : ℝ) ≤ exp R ∧
      (tau q.1 : ℝ) ≤ H ∧ (tau q.2 : ℝ) ≤ H) :
    ‖∑ n ∈ Ico N (2*N), if dyadicSmoothPair w n ∈ S then
      (if tauRoughDifference w n = t (dyadicSmoothPair w n) then (1 : ℂ) else 0) -
        smoothingKernel η R ((tauRoughDifference w n - t (dyadicSmoothPair w n) : ℤ) : ℝ)
      else 0‖ ≤ C * (S.card : ℝ) * H^2 * E := by
  have Hraw := task N w R H E C η hN hw hR hH hE hC η.continuous hone hCη hAP S t hadm hsize
  change ‖∑ n ∈ Ico N (2*N), if dyadicSmoothPair w n ∈ S then
    (if tauRoughDifference w n = t (dyadicSmoothPair w n) then (1 : ℂ) else 0) -
      torusKernel η R (tauRoughDifference w n - t (dyadicSmoothPair w n)) else 0‖ ≤ _ at Hraw
  simpa only [torusKernel_eq η heven hoff hR] using Hraw

/-- The raw, unnormalised marked model test, with its source prefactor. -/
def markedBandInput (N z w : ℕ) (S : Finset (ℕ × ℕ)) (E : ℝ) : Prop :=
  let band := z.primesLE \ w.primesLE
  ∀ (F : ℕ × ℕ → ℤ → ℂ) (Q : ℝ), 0 ≤ Q → (∀ i ∈ S, ∀ j, ‖F i j‖ ≤ Q) →
    ‖(∑ n ∈ Ico N (2*N), ∑ i ∈ S, if dyadicSmoothPair w n = i then
          F i (primeBandDifference .total band n) else 0) -
       (N : ℂ) * ∑ i ∈ S, (smoothPairModelMass w i : ℂ) *
         ∫ j, F i j ∂primeModelSum .total (fun p : band => (p : ℕ))‖ ≤ Q*E

theorem markedBand_from_source (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput) :
    ∃ K > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {N z w : ℕ} {v : ℝ}, 1 < (N : ℝ) →
      8 ≤ v → v ≤ log N/4 → 2 ≤ z → (z:ℝ) ≤ N^(1/v^2:ℝ) → w ≤ z →
      ∀ S, (∀ i ∈ S, admissibleSmoothPair w i) →
        markedBandInput N z w S (K*N*exp (-c*v)) := by
  obtain ⟨K,hK,c,hc,h⟩ := tau_joint_band_test hF hT
  refine ⟨K,hK,c,hc,?_⟩
  intro N z w v hN hv hvN hz hzc hw S hS F Q hQ hF'
  simpa only [mul_assoc] using h hN hv hvN hz hzc hw S hS F hQ hF'

/-- The all-target model premise consumed by the public B task. -/
theorem modelBand_from_source (hM : MertensInput) (η : 𝓢(ℝ,ℂ)) (h0 : η 0 = 1)
    (hoff : ∀ x : ℝ, 2 < |x| → η x = 0) :
    ∃ K > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, sqrt X/2 ≤ x → x ≤ X →
      let U := log (log X)
      let R := U^(1/4 : ℝ)
      ∀ w : ℝ, w ≤ U → ∀ (mode : PrimeCountMode) (t : ℤ),
        let band := modelPrimeBand w (lowPrimeCutoff x U)
        let M := primeModelSum mode (fun p : band => (p : ℕ))
        ‖smoothedPointMass M η R t - (latticeGaussianMass U t : ℂ)‖ ≤ K*R/U := by
  obtain ⟨K,hK,h⟩ := smoothed_independent_band hM η h0 hoff
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with X hX
  intro x hx hx' U R w hw mode t
  exact (hX x hx hx' w hw mode t).1

theorem envelope_range_sharp {R : ℝ} (hR : 1 ≤ R) (j : ℤ) :
    0 ≤ latticeEnvelope R j ∧ latticeEnvelope R j ≤ 1/R := by
  refine ⟨(latticeEnvelope_range hR j).1,?_⟩
  have hp : 0 < R := by linarith
  rw [latticeEnvelope, div_le_div_iff₀ (by positivity) hp, one_mul]
  nlinarith only [mul_self_le_mul_self hp.le (le_add_of_nonneg_right (abs_nonneg (j : ℝ)))]

theorem bandSum_probability (mode : PrimeCountMode) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) : IsProbabilityMeasure (primeModelSum mode (fun p : S => (p : ℕ))) := by
  let probs (p : S) : IsProbabilityMeasure (jumpLaw mode ((p : ℕ) : ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp p p.2).two_le))
  unfold primeModelSum independentJumpLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem sourceB (task : markedJointKernelTransfer) (N z w : ℕ) (S : Finset (ℕ × ℕ))
    (hadm : ∀ q ∈ S, admissibleSmoothPair w q) (η : 𝓢(ℝ,ℂ))
    (U R d E P A B g : ℝ) (hR : 1 ≤ R) (hd : 0 ≤ d) (hdR : d ≤ R)
    (hE : 0 ≤ E) (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : 0 ≤ g)
    (hk : ∀ j : ℤ, ‖smoothingKernel η R j‖ ≤ A/R)
    (hper : ∀ i e : ℤ, |(e:ℝ)| ≤ R → ‖smoothingKernel η R ((i+e:ℤ):ℝ) -
      smoothingKernel η R i‖ ≤ B*(|(e:ℝ)|/R)*latticeEnvelope R i)
    (hjoint : markedBandInput N z w S E)
    (hshift : ∀ n ∈ Ico N (2*N), dyadicSmoothPair w n ∈ S →
      |((tauRoughDifference w n - primeBandDifference .total (z.primesLE \ w.primesLE) n : ℤ) : ℝ)| ≤ d)
    (t : ℕ × ℕ → ℤ) :
    let M := primeModelSum .total (fun p : ↥(z.primesLE \ w.primesLE) => (p : ℕ))
    (∀ j : ℤ, M.real {j} ≤ P) →
    (∀ k : ℤ, ‖smoothedPointMass M η R k - (latticeGaussianMass U k : ℂ)‖ ≤ g) →
    ‖(∑ n ∈ Ico N (2*N), if dyadicSmoothPair w n ∈ S then
        smoothingKernel η R ((tauRoughDifference w n - t (dyadicSmoothPair w n) : ℤ) : ℝ) else 0) -
        (N:ℂ) * ∑ q ∈ S, (smoothPairModelMass w q : ℂ) * (latticeGaussianMass U (t q) : ℂ)‖ ≤
      (N:ℝ)*g + (A/R)*E + B*(d/R)*((N:ℝ)*P*4 + E/R) := by
  intro M hcap hgauss
  let band := z.primesLE \ w.primesLE
  have hprob : IsProbabilityMeasure M := bandSum_probability .total band
    (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  let _ := hprob
  apply task (Ico N (2*N)) S (dyadicSmoothPair w) (tauRoughDifference w)
    (primeBandDifference .total band) (smoothPairModelMass w) M hprob
    N R d E P A B 4 g (fun j => smoothingKernel η R j) (latticeEnvelope R)
    (fun k => latticeGaussianMass U k) (Nat.cast_nonneg _) hR hd hdR hE hP hA hB
    (by norm_num) hg (fun _ _ => measureReal_nonneg) (smoothPairModelMass_sum_le_one S hadm)
    (envelope_range_sharp hR) (latticeEnvelope_bound hR).1 (latticeEnvelope_bound hR).2 hk hper hcap
    _ hjoint hshift t
  intro k
  simpa only [Int.cast_sub, integral_smoothingKernel_eq M η hR] using hgauss k

theorem sourceV (task : primeValuationMoment) (N l h : ℕ) :
    (∑ n ∈ Icc 1 (3*N), (3/2 : ℝ) ^ primeBandCount .total (l*h).primeFactors n) ≤
      ((3*N : ℕ) : ℝ) * ∏ p ∈ (l*h).primeFactors, ((p : ℝ)-1)/((p : ℝ)-3/2) :=
  task (l*h).primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) (3*N) (3/2)
    (by norm_num) (by norm_num)

def bandCoords (P : Finset ℕ) (m₁ m₂ : PrimeCountMode) (x : P → ℤ) : ℤ × ℤ :=
  (∑ p : P, (pairCoord m₁ (-x p).toNat : ℤ), ∑ p : P, (pairCoord m₂ (x p).toNat : ℤ))

def shiftedI (N l : ℕ) (b : ℤ) : Finset ℕ :=
  (Ico N (2*N)).filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (l : ℤ)])

def retainedPair (z l h : ℕ) (m₁ m₂ : PrimeCountMode) (n : ℕ) : ℤ × ℤ :=
  bandCoords (shiftedPrimes z l h) m₁ m₂ (shiftedSmoothState z l h (shiftedSmoothPair z l h n))

def fullPair (h : ℕ) (m₁ m₂ : PrimeCountMode) (n : ℕ) : ℤ × ℤ :=
  ((primeCountVal m₁ n : ℤ), (primeCountVal m₂ (n+h) : ℤ))

theorem retained_coordinates {n z l h : ℕ} (hn : 0 < n) (m₁ m₂ : PrimeCountMode) :
    retainedPair z l h m₁ m₂ n =
      ((primeBandCount m₁ (shiftedPrimes z l h) n : ℤ),
       (primeBandCount m₂ (shiftedPrimes z l h) (n+h) : ℤ)) := by
  let P := shiftedPrimes z l h
  have hc (p : P) :
      (-(shiftedSmoothState z l h (shiftedSmoothPair z l h n) p)).toNat = n.factorization p ∧
      (shiftedSmoothState z l h (shiftedSmoothPair z l h n) p).toNat = (n+h).factorization p := by
    have hpn := (mem_filter.mp p.2).2
    have hzero : n.factorization p = 0 ∨ (n+h).factorization p = 0 := by
      by_cases hp : (p : ℕ) ∣ n
      · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd fun hp' =>
            hpn (dvd_mul_of_dvd_right ((Nat.dvd_add_right hp).mp hp') l))
      · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hp)
    change ( -(((smoothPartOn P (n+h)).factorization p : ℤ) - (smoothPartOn P n).factorization p)).toNat = _ ∧
      (((smoothPartOn P (n+h)).factorization p : ℤ) - (smoothPartOn P n).factorization p).toNat = _
    rw [smoothPartOn_factorization (by omega : n+h ≠ 0), smoothPartOn_factorization hn.ne']
    simp only [p.2, ite_true]
    rcases hzero with he | he <;> rw [he] <;> constructor <;> omega
  have hm (s : PrimeCountMode) (v : ℕ) : pairCoord s v = modeMultiplicity s v := by cases s <;> rfl
  apply Prod.ext
  · change (∑ p : P, (pairCoord m₁ (-(shiftedSmoothState z l h (shiftedSmoothPair z l h n) p)).toNat : ℤ))
        = (primeBandCount m₁ P n : ℤ)
    rw [primeBandCount, Nat.cast_sum, ← Finset.sum_coe_sort P]
    exact Finset.sum_congr rfl fun p _ => by rw [(hc p).1, hm]
  · change (∑ p : P, (pairCoord m₂ (shiftedSmoothState z l h (shiftedSmoothPair z l h n) p).toNat : ℤ))
        = (primeBandCount m₂ P (n+h) : ℤ)
    rw [primeBandCount, Nat.cast_sum, ← Finset.sum_coe_sort P]
    exact Finset.sum_congr rfl fun p _ => by rw [(hc p).2, hm]

def shiftedBandInput (N z l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode) (ε : ℝ) : Prop :=
  let M := primeModel2D m₁ m₂ (shiftedPrimes z l h)
  ∀ (G : ℤ × ℤ → ℂ) (B : ℝ), 0 ≤ B → (∀ x, ‖G x‖ ≤ B) →
    ‖(((l:ℝ)/N : ℝ) : ℂ) * (∑ n ∈ shiftedI N l b, G (retainedPair z l h m₁ m₂ n)) -
      ∫ x, G x ∂M‖ ≤ ε*B

theorem shiftedBand_from_source (hF : FundamentalSieveLemmaInput) (hT : SmoothNumberTailInput) :
    ∃ K > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {N z l h : ℕ} {b : ℤ} {v : ℝ}, 1 < (N : ℝ) →
      16 ≤ v → v ≤ log N/8 → 2 ≤ z → (z:ℝ) ≤ N^(1/v^2:ℝ) → 1 ≤ l → (l:ℝ) ≤ N^(1/8:ℝ) →
      1 ≤ h → h ≤ N → ∀ m₁ m₂, shiftedBandInput N z l h b m₁ m₂ (l*K*exp (-c*v)) := by
  obtain ⟨K,hK,c,hc,H⟩ := shiftedPair_dyadic_test_transfer hF hT
  refine ⟨K,hK,c,hc,?_⟩
  intro N z l h b v hN hv hvN hz hzc hl hlN hh hhN m₁ m₂ G B hB hG
  let P := shiftedPrimes z l h
  let law := independentJumpLaw .total (fun p : P => (p : ℕ))
  let M := primeModel2D m₁ m₂ P
  have raw := H (b:=b) hN hv hvN hz hzc hl hlN hh hhN
      (fun x => G (bandCoords P m₁ m₂ x)) hB (fun x => hG _)
  have push : (∫ x, G (bandCoords P m₁ m₂ x) ∂law) = ∫ y, G y ∂M := by
    unfold M primeModel2D
    rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    rfl
  let T := ∑ n ∈ shiftedI N l b, G (retainedPair z l h m₁ m₂ n)
  let J := ∫ y, G y ∂M
  change ‖T - ((N:ℂ)/l) * (∫ x, G (bandCoords P m₁ m₂ x) ∂law)‖ ≤ B*K*N*exp (-c*v) at raw
  rw [push] at raw
  have hNp : (0:ℝ) < N := by linarith
  have hlp : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hnC : (N:ℂ) ≠ 0 := by exact_mod_cast hNp.ne'
  have hlC : (l:ℂ) ≠ 0 := by exact_mod_cast hlp.ne'
  have heq : (((l:ℝ)/N : ℝ) : ℂ)*T - J = (((l:ℝ)/N : ℝ) : ℂ)*(T - ((N:ℂ)/l)*J) := by
    push_cast
    field_simp
  change ‖(((l:ℝ)/N : ℝ) : ℂ)*T - J‖ ≤ _
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left raw (by positivity : 0 ≤ (l:ℝ)/N)).trans_eq
    (by field_simp <;> ring)

def sourceK (task : exceptionalKernelTransfer) (N z l h : ℕ) (b : ℤ) (m₁ m₂ : PrimeCountMode)
    (hprob : IsProbabilityMeasure (primeModel2D m₁ m₂ (shiftedPrimes z l h)))
    (R d ε δ P a c : ℝ) (η : 𝓢(ℝ,ℂ)) :=
  task (shiftedI N l b) (retainedPair z l h m₁ m₂) (fullPair h m₁ m₂)
    (primeModel2D m₁ m₂ (shiftedPrimes z l h)) hprob ((l:ℝ)/N) R d ε δ P 4 a c
    (fun j : ℤ => smoothingKernel η R j) (latticeEnvelope R)

theorem shiftedDyadicMerge (emp model : Measure (ℤ × ℤ)) [IsFiniteMeasure emp] [IsFiniteMeasure model]
    (η : 𝓢(ℝ,ℂ)) (heven : Function.Even (η : ℝ → ℂ))
    (hone : ∀ x : ℝ, |x| ≤ 1 → η x = 1) (hoff : ∀ x : ℝ, 2 < |x| → η x = 0)
    {U R H dLow δ : ℝ} (hU : 0 < U) (hR : 4 < R) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hhi : ∀ x y : ℝ, |x| ≤ 1/2 → |y| ≤ 1/2 → (1/R ≤ |x| ∨ 1/R ≤ |y|) →
      ‖charFun2D emp x y‖ ≤ H)
    (hlow : ∀ k₁ k₂ : ℤ, ‖smoothed2D emp η R k₁ k₂ - smoothed2D model η R k₁ k₂‖ ≤ dLow)
    (hmodel : ∀ k₁ k₂ : ℤ, |model.real {(k₁,k₂)} - gaussian2D U k₁ k₂| ≤ δ) :
    ∃ A ≥ (0:ℝ), ∀ k₁ k₂ : ℤ, ‖(emp.real {(k₁,k₂)} : ℂ) - (gaussian2D U k₁ k₂ : ℂ)‖ ≤
      (1+((SchwartzMap.seminorm ℝ 0 0) η)^2)*H + dLow + A*(δ+R/U^(3/2:ℝ)) := by
  obtain ⟨A,hA,hm⟩ := smoothed2D_gaussian_error η (hone 0 (by norm_num)) hoff
  refine ⟨A,hA,?_⟩
  intro k₁ k₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
      (point_mass_unsmoothing_2D emp η heven hone hoff hR hH hhi k₁ k₂) (hlow k₁ k₂)))
    (hm model hU (by linarith) hδ hmodel k₁ k₂))

end
end ElliottCommunity108.Glue
