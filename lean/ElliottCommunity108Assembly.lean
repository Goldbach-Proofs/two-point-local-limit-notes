import ElliottCommunity108Glue

namespace ElliottCommunity108.Glue

open AllScalesEPSElliott Finset MeasureTheory Real
open scoped Classical SchwartzMap FourierTransform

noncomputable section

/-- The literal marked dyadic count used by the ratio application. -/
def markedDyadicCount (N w : ℕ) (S : Finset (ℕ × ℕ)) (t : ℕ × ℕ → ℤ) : ℂ :=
  ∑ n ∈ Ico N (2*N), if dyadicSmoothPair w n ∈ S then
    (if tauRoughDifference w n = t (dyadicSmoothPair w n) then (1 : ℂ) else 0) else 0

theorem markedDyadicMerge (N w : ℕ) (S : Finset (ℕ × ℕ)) (t : ℕ × ℕ → ℤ)
    (η : 𝓢(ℝ,ℂ)) (R U fErr bErr : ℝ)
    (hf : ‖∑ n ∈ Ico N (2*N), if dyadicSmoothPair w n ∈ S then
      (if tauRoughDifference w n = t (dyadicSmoothPair w n) then (1 : ℂ) else 0) -
      smoothingKernel η R ((tauRoughDifference w n - t (dyadicSmoothPair w n) : ℤ) : ℝ)
      else 0‖ ≤ fErr)
    (hb : ‖(∑ n ∈ Ico N (2*N), if dyadicSmoothPair w n ∈ S then
      smoothingKernel η R ((tauRoughDifference w n - t (dyadicSmoothPair w n) : ℤ) : ℝ) else 0) -
      (N:ℂ) * ∑ q ∈ S, (smoothPairModelMass w q : ℂ) * (latticeGaussianMass U (t q) : ℂ)‖ ≤ bErr) :
    ‖markedDyadicCount N w S t -
     (N:ℂ) * ∑ q ∈ S, (smoothPairModelMass w q : ℂ) * (latticeGaussianMass U (t q) : ℂ)‖
      ≤ fErr + bErr := by
  let K : ℕ → ℂ := fun n => if dyadicSmoothPair w n ∈ S then
    smoothingKernel η R ((tauRoughDifference w n - t (dyadicSmoothPair w n) : ℤ) : ℝ) else 0
  have sub : ‖markedDyadicCount N w S t - ∑ n ∈ Ico N (2*N), K n‖ ≤ fErr := by
    unfold markedDyadicCount
    rw [← sum_sub_distrib]
    convert hf using 2
    apply sum_congr rfl
    intro n _
    by_cases h : dyadicSmoothPair w n ∈ S <;> simp [K,h]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ Ico N (2*N), K n) _).trans (add_le_add sub hb)

/-- Finite empirical law, including AP weights which need not give total mass one. -/
def weightedPairLaw (I : Finset ℕ) (Z : ℕ → ℤ × ℤ) (σ : ℝ) : Measure (ℤ × ℤ) :=
  ENNReal.ofReal σ • ∑ n ∈ I, Measure.dirac (Z n)

instance (I : Finset ℕ) (Z : ℕ → ℤ × ℤ) (σ : ℝ) : IsFiniteMeasure (weightedPairLaw I Z σ) := by
  constructor
  simp [weightedPairLaw]
  finiteness

theorem weightedPairLaw_integral (I : Finset ℕ) (Z : ℕ → ℤ × ℤ) {σ : ℝ} (hσ : 0 ≤ σ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : ℤ × ℤ → F) :
    (∫ x, G x ∂weightedPairLaw I Z σ) = σ • ∑ n ∈ I, G (Z n) := by
  rw [weightedPairLaw, integral_smul_measure, ENNReal.toReal_ofReal hσ,
      integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

theorem weightedPairLaw_mass (I : Finset ℕ) (Z : ℕ → ℤ × ℤ) {σ : ℝ} (hσ : 0 ≤ σ)
    (k : ℤ × ℤ) :
    (weightedPairLaw I Z σ).real {k} = σ * ((I.filter (fun n => Z n = k)).card : ℝ) := by
  rw [← integral_indicator_one (measurableSet_singleton k), weightedPairLaw_integral I Z hσ]
  simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, sum_boole, smul_eq_mul]

/-- Turn the public K conclusion into the low-frequency premise of shiftedDyadicMerge. -/
theorem weightedPairLaw_smoothing_error (I : Finset ℕ) (Z : ℕ → ℤ × ℤ)
    (model : Measure (ℤ × ℤ)) [IsFiniteMeasure model] (η : 𝓢(ℝ,ℂ))
    {R σ dLow : ℝ} (hR : 1 ≤ R) (hσ : 0 ≤ σ)
    (hK : ∀ k : ℤ × ℤ,
      let F : ℤ × ℤ → ℂ := fun x => smoothingKernel η R ((x.1-k.1 : ℤ) : ℝ) *
        smoothingKernel η R ((x.2-k.2 : ℤ) : ℝ)
      ‖(σ:ℂ) * (∑ n ∈ I, F (Z n)) - ∫ x, F x ∂model‖ ≤ dLow) :
    ∀ k₁ k₂ : ℤ, ‖smoothed2D (weightedPairLaw I Z σ) η R k₁ k₂ -
      smoothed2D model η R k₁ k₂‖ ≤ dLow := by
  intro k₁ k₂
  rw [← integral_smoothingKernel2D_eq _ η hR k₁ k₂, ← integral_smoothingKernel2D_eq model η hR k₁ k₂,
    weightedPairLaw_integral I Z hσ, Complex.real_smul]
  simpa only [Int.cast_sub] using hK (k₁,k₂)

end
end ElliottCommunity108.Glue
