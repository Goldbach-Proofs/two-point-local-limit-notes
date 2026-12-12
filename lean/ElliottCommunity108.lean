import Mathlib

namespace ElliottCommunity108

def markedClassUnsmoothing : Prop := by
  classical
  exact ∀ (N w : ℕ) (R H E C : ℝ) (η : ℝ → ℂ),
    1 < N → 1 ≤ w → 4 < R → 1 ≤ H → 0 ≤ E → 0 ≤ C →
    Continuous η → (∀ x : ℝ, |x| ≤ 1 → η x = 1) →
    (∀ x : ℝ, ‖1 - η x‖ ≤ C) →
    let e : ℝ → ℤ → ℂ := fun α k =>
      Complex.exp ((2 * Real.pi * α * (k : ℝ) : ℝ) * Complex.I)
    let d : ℕ → ℕ := fun n =>
      Finset.prod (n.primeFactors.filter (fun p => p ≤ w)) (fun p => p ^ n.factorization p)
    let j : ℕ → ℕ × ℕ := fun n => (d n, d (n+1))
    let D : ℕ → ℤ := fun n =>
      (ArithmeticFunction.cardFactors ((n+1) / d (n+1)) : ℤ) -
        (ArithmeticFunction.cardFactors (n / d n) : ℤ)
    let K : ℤ → ℂ := fun k => intervalIntegral
      (fun α : ℝ => η (R*α) * e α k) (-(1/2) : ℝ) (1/2) MeasureTheory.volume
    let mult : (ℕ → ℂ) → Prop := fun f =>
      f 1 = 1 ∧ (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b
    (∀ α : ℝ, 1/R ≤ |α| → |α| ≤ 1/2 →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp (4*R) →
      ∀ r < l, ∀ f g : ℕ → ℂ, mult f → mult g →
      (∀ p : ℕ, p.Prime → w < p → f p = e α 1) →
      ‖Finset.sum (Finset.Ico N (2*N)) (fun n =>
        if Nat.ModEq l n r then f n * g (n+1) else 0)‖ ≤ E) →
    ∀ (S : Finset (ℕ × ℕ)) (t : ℕ × ℕ → ℤ),
      (∀ q ∈ S, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1.Coprime q.2 ∧
        (∀ p ∈ q.1.primeFactors, p ≤ w) ∧ (∀ p ∈ q.2.primeFactors, p ≤ w)) →
      (∀ q ∈ S, (q.1 : ℝ) ≤ Real.exp R ∧ (q.2 : ℝ) ≤ Real.exp R ∧
        (q.1.divisors.card : ℝ) ≤ H ∧ (q.2.divisors.card : ℝ) ≤ H) →
      ‖Finset.sum (Finset.Ico N (2*N)) (fun n =>
        if j n ∈ S then (if D n = t (j n) then (1 : ℂ) else 0) -
          K (D n - t (j n)) else 0)‖ ≤ C * (S.card : ℝ) * H^2 * E

def markedJointKernelTransfer : Prop := by
  classical
  exact ∀ (I : Finset ℕ) (S : Finset (ℕ × ℕ)) (j : ℕ → ℕ × ℕ)
    (D Z : ℕ → ℤ) (w : ℕ × ℕ → ℝ) (μ : MeasureTheory.Measure ℤ),
    MeasureTheory.IsProbabilityMeasure μ →
    ∀ (L R d E P A B V g : ℝ) (K : ℤ → ℂ) (W G : ℤ → ℝ),
    0 ≤ L → 1 ≤ R → 0 ≤ d → d ≤ R → 0 ≤ E → 0 ≤ P →
    0 ≤ A → 0 ≤ B → 0 ≤ V → 0 ≤ g →
    (∀ q ∈ S, 0 ≤ w q) → Finset.sum S w ≤ 1 →
    (∀ i : ℤ, 0 ≤ W i ∧ W i ≤ 1/R) → Summable W → (∑' i : ℤ, W i) ≤ V →
    (∀ i : ℤ, ‖K i‖ ≤ A/R) →
    (∀ i e : ℤ, |(e : ℝ)| ≤ R →
      ‖K (i+e) - K i‖ ≤ B * (|(e : ℝ)| / R) * W i) →
    (∀ i : ℤ, μ.real {i} ≤ P) →
    (∀ t : ℤ, ‖MeasureTheory.integral μ (fun k : ℤ => K (k-t)) - (G t : ℂ)‖ ≤ g) →
    (∀ (F : ℕ × ℕ → ℤ → ℂ) (Q : ℝ), 0 ≤ Q →
      (∀ q ∈ S, ∀ k, ‖F q k‖ ≤ Q) →
      ‖Finset.sum I (fun n => Finset.sum S (fun q =>
        if j n = q then F q (Z n) else 0)) -
        (L : ℂ) * Finset.sum S (fun q =>
          (w q : ℂ) * MeasureTheory.integral μ (F q))‖ ≤ Q * E) →
    (∀ n ∈ I, j n ∈ S → |((D n - Z n : ℤ) : ℝ)| ≤ d) →
    ∀ t : ℕ × ℕ → ℤ,
      ‖Finset.sum I (fun n => if j n ∈ S then K (D n - t (j n)) else 0) -
        (L : ℂ) * Finset.sum S (fun q => (w q : ℂ) * (G (t q) : ℂ))‖ ≤
        L*g + (A/R)*E + B*(d/R)*(L*P*V + E/R)

def primeValuationMoment : Prop := by
  classical
  exact ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∀ (M : ℕ) (s : ℝ), 1 < s → s < 2 →
      Finset.sum (Finset.Icc 1 M)
        (fun t : ℕ => s ^ (Finset.sum P (fun p : ℕ => t.factorization p))) ≤
      (M : ℝ) * Finset.prod P (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - s))

def exceptionalKernelTransfer : Prop := by
  classical
  exact ∀ (I : Finset ℕ) (A Z : ℕ → ℤ × ℤ)
    (μ : MeasureTheory.Measure (ℤ × ℤ)), MeasureTheory.IsProbabilityMeasure μ →
    ∀ (σ R d ε δ P S a b : ℝ) (K : ℤ → ℂ) (W : ℤ → ℝ),
    0 ≤ σ → 1 ≤ R → 0 ≤ d → d ≤ R →
    0 ≤ ε → 0 ≤ δ → 0 ≤ P → 0 ≤ S → 0 ≤ a → 0 ≤ b →
    (∀ j, 0 ≤ W j ∧ W j ≤ 1 / R) → Summable W → (∑' j : ℤ, W j) ≤ S →
    (∀ j, ‖K j‖ ≤ a * W j) →
    (∀ j e : ℤ, |(e : ℝ)| ≤ R →
      ‖K (j + e) - K j‖ ≤ b * (|(e : ℝ)| / R) * W j) →
    (∀ x : ℤ × ℤ, μ.real {x} ≤ P) →
    (∀ (G : ℤ × ℤ → ℂ) (B : ℝ), 0 ≤ B → (∀ x, ‖G x‖ ≤ B) →
      ‖(σ : ℂ) * Finset.sum I (fun n => G (A n)) -
        MeasureTheory.integral μ G‖ ≤ ε * B) →
    σ * ((I.filter (fun n =>
      d < |(((Z n).1 - (A n).1 : ℤ) : ℝ)| ∨
      d < |(((Z n).2 - (A n).2 : ℤ) : ℝ)|)).card : ℝ) ≤ δ →
    ∀ k : ℤ × ℤ,
      let F : ℤ × ℤ → ℂ := fun x => K (x.1 - k.1) * K (x.2 - k.2)
      ‖(σ : ℂ) * Finset.sum I (fun n => F (Z n)) -
        MeasureTheory.integral μ F‖ ≤
        b * (2 * a + b) * (d / R) * (P * S ^ 2 + ε / R ^ 2) +
        (a ^ 2 / R ^ 2) * (2 * δ + ε)

end ElliottCommunity108
