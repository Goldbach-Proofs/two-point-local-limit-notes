import Item1.Counts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace ElliottItem1

open AllScalesEPSElliott MeasureTheory Set Finset Real
open scoped Classical

noncomputable section

/-- The two odd products eventually satisfy the marked relation in the independent
uniform-coordinate probability model. -/
def ratioModelEvent (a b : ℕ) : Set (ℕ → ↑unitInterval) :=
  {u | ∃ w₀ : ℕ, ∀ w ≥ w₀, b * oddDivisorProduct w u true = a * oddDivisorProduct w u false}

def ratioConstant (a b : ℕ) : ℝ := tauProductLaw.real (ratioModelEvent a b)

def ratioCut (a b w : ℕ) : ℝ :=
  tauProductLaw.real {u | b * oddDivisorProduct w u true = a * oddDivisorProduct w u false}

theorem ratioConstant_nonneg (a b : ℕ) : 0 ≤ ratioConstant a b := measureReal_nonneg

theorem ratioConstant_le_one (a b : ℕ) : ratioConstant a b ≤ 1 := measureReal_le_one

-- The pinned TauOddPartTail module uses these tail helpers privately. Their
-- bounds apply before a choice of mark, so the same proofs work here.
private def boundary (p j : ℕ) (hp : 1 ≤ p) : ↑unitInterval :=
  ⟨((p:ℝ)^j)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp))⟩

private def extreme (p : ℕ) : Set (ℕ → ↑unitInterval) :=
  {u | 2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p : ℝ))}

private theorem extreme_measure {p : ℕ} (hp : 1 < p) :
    tauProductLaw (extreme p) ≤ ENNReal.ofReal (2 / (p:ℝ)^2) := by
  let s := Ioc (0 : ↑unitInterval) (boundary p 2 hp.le)
  have hs : MeasurableSet s := measurableSet_Ioc
  let ev : (ℕ → ↑unitInterval) → ↑unitInterval := fun u => u p
  have he : MeasurePreserving ev tauProductLaw volume := measurePreserving_eval_infinitePi _ _
  have hse := unitInterval.measurePreserving_symm.comp he
  have hset : extreme p = ev ⁻¹' s ∪ (unitInterval.symm ∘ ev) ⁻¹' s := by
    have hh := valuationQuantile_tail (p:=p) (j:=2) hp (by decide)
    ext u
    change (2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1 - (u p:ℝ))) ↔ _
    change _ ↔ u p ∈ s ∨ unitInterval.symm (u p) ∈ s
    rw [show s = {v : ↑unitInterval | 2 ≤ valuationQuantile p v} from hh.symm]
    rfl
  rw [hset]
  apply (measure_union_le _ _).trans
  rw [he.measure_preimage hs.nullMeasurableSet, hse.measure_preimage hs.nullMeasurableSet]
  change volume (Ioc (0 : ↑unitInterval) _) + volume (Ioc (0 : ↑unitInterval) _) ≤ _
  rw [unitInterval.volume_Ioc]
  change ENNReal.ofReal (((p:ℝ)^2)⁻¹ - 0) + ENNReal.ofReal (((p:ℝ)^2)⁻¹ - 0) ≤ _
  rw [sub_zero]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  ring

private def badAfter (w : ℕ) : Set (ℕ → ↑unitInterval) := ⋃ k : ℕ, extreme (w+k+1)

private theorem badAfter_measure {w : ℕ} (hw : 0 < w) :
    tauProductLaw (badAfter w) ≤ ENNReal.ofReal (2/(w:ℝ)) := by
  apply (measure_iUnion_le _).trans
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  apply (sum_le_sum fun i _ => extreme_measure (p:=w+i+1) (by omega)).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpartial (N : ℕ) :
      (∑ i ∈ range N, 2 / ((w+i+1 : ℕ):ℝ)^2) ≤ 2/(w:ℝ) - 2/((w+N:ℕ):ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      have hwN : 0 < ((w+N:ℕ):ℝ) := by exact_mod_cast (show 0 < w+N by omega)
      push_cast at *
      field_simp
      nlinarith only [sq_nonneg ((w:ℝ)+N), hwN]
  exact (hpartial n).trans (sub_le_self _ (by positivity))

private theorem oddDivisorProduct_stable {w k : ℕ} (hwk : w ≤ k)
    {u : ℕ → ↑unitInterval} (hu : u ∉ badAfter w) (b : Bool) :
    oddDivisorProduct k u b = oddDivisorProduct w u b := by
  symm
  apply prod_subset
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hwk, Nat.prime_of_mem_primesLE hp⟩
  · intro p hp hx
    have hpw : w < p := by
      by_contra! h
      exact hx (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hp⟩)
    obtain ⟨i, hpi⟩ : ∃ i, p = w+i+1 := ⟨p-w-1, by omega⟩
    have hnot : u ∉ extreme p := by
      rw [hpi]
      exact fun he => hu (mem_iUnion.mpr ⟨i, he⟩)
    change ¬(2 ≤ valuationQuantile p (u p) ∨ 2 ≤ valuationQuantile p (1-(u p:ℝ))) at hnot
    have hv : valuationQuantile p (if b then 1 - (u p:ℝ) else (u p:ℝ)) ≤ 1 := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    generalize valuationQuantile p _ = j at hv ⊢
    interval_cases j <;> norm_num [oddPart, Nat.Prime.factorization_self Nat.prime_two]


theorem ratio_truncation_error (a b : ℕ) {w : ℕ} (hw : 0 < w) :
    |ratioConstant a b - ratioCut a b w| ≤ 2/(w:ℝ) := by
  let eventual := ratioModelEvent a b
  let atCut : Set (ℕ → ↑unitInterval) :=
    {u | b * oddDivisorProduct w u true = a * oddDivisorProduct w u false}
  have agrees {u : ℕ → ↑unitInterval} (hu : u ∉ badAfter w) : u ∈ eventual ↔ u ∈ atCut := by
    constructor
    · rintro ⟨k, hk⟩
      have h := hk (max k w) (le_max_left ..)
      change b * oddDivisorProduct w u true = a * oddDivisorProduct w u false
      simpa only [oddDivisorProduct_stable (le_max_right k w) hu] using h
    · intro h
      change b * oddDivisorProduct w u true = a * oddDivisorProduct w u false at h
      exact ⟨w, fun k hk => by simpa only [oddDivisorProduct_stable hk hu] using h⟩
  have hle (A B : Set (ℕ → ↑unitInterval)) (h : A ⊆ B ∪ badAfter w) :
      tauProductLaw.real A ≤ tauProductLaw.real B + 2/(w:ℝ) := by
    apply (measureReal_mono h).trans ((measureReal_union_le ..).trans _)
    apply add_le_add_right
    exact (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr (badAfter_measure hw)
      |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have h1 := hle eventual atCut (fun u h => by
    by_cases he : u ∈ badAfter w
    · exact Or.inr he
    · exact Or.inl ((agrees he).mp h))
  have h2 := hle atCut eventual (fun u h => by
    by_cases he : u ∈ badAfter w
    · exact Or.inr he
    · exact Or.inl ((agrees he).mpr h))
  change |tauProductLaw.real eventual - tauProductLaw.real atCut| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- The pinned TauSmoothClassLaw uses this disjointness privately. The marked
-- finite-cut law uses that same coordinate map.
private def leftVal (p : ℕ) (u : ↑unitInterval) := valuationQuantile p u

private def rightVal (p : ℕ) (u : ↑unitInterval) := leftVal p (unitInterval.symm u)

private theorem disjoint_vals {p : ℕ} (hp : p.Prime) :
    ∀ᵐ u : ↑unitInterval, leftVal p u = 0 ∨ rightVal p u = 0 := by
  let mid : ↑unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  filter_upwards [(volume : Measure ↑unitInterval).ae_ne mid] with u hu
  by_contra! hb
  have bound (x : ↑unitInterval) (hx : leftVal p x ≠ 0) : (x:ℝ) ≤ (p:ℝ)⁻¹ := by
    have he : x ∈ {v : ↑unitInterval | 1 ≤ valuationQuantile p v} := Nat.pos_of_ne_zero hx
    rw [valuationQuantile_tail hp.one_lt (by decide)] at he
    have h' : (x:ℝ) ≤ ((p:ℝ)^1)⁻¹ := he.2
    simpa using h'
  have h1 := bound u hb.1
  have h2 := bound (unitInterval.symm u) hb.2
  change 1-(u:ℝ) ≤ (p:ℝ)⁻¹ at h2
  have hhalf : (p:ℝ)⁻¹ ≤ 1/2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le)
  apply hu
  apply Subtype.ext
  change (u:ℝ) = 1/2
  linarith only [h1,h2,hhalf]


private def ratioJumpEvent (a b w : ℕ) : Set (Nat.primesLE w → ℤ) :=
  {x | b * (∏ p, oddPart ((x p).toNat+1)) = a * (∏ p, oddPart ((-x p).toNat+1))}

private theorem ratioCut_eq_jumpLaw (a b w : ℕ) :
    ratioCut a b w =
      (independentJumpLaw .total (fun p : Nat.primesLE w => (p:ℕ))).real (ratioJumpEvent a b w) := by
  let S := Nat.primesLE w
  let f (u : ℕ → ↑unitInterval) (p : S) := quantileJump p (u p)
  let μ := independentJumpLaw .total (fun p : S => (p:ℕ))
  have hp (p : S) : Nat.Prime (p:ℕ) := Nat.prime_of_mem_primesLE p.2
  let probs (p : S) : IsProbabilityMeasure (jumpLaw .total ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (hp p).two_le))
  have hres : MeasurePreserving S.restrict tauProductLaw (Measure.pi (fun _ : S => (volume : Measure ↑unitInterval))) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict ..⟩
  have hmap : MeasurePreserving f tauProductLaw μ :=
    (measurePreserving_pi (fun _ : S => (volume : Measure ↑unitInterval))
      (fun p : S => jumpLaw .total ((p:ℕ):ℝ)⁻¹) (fun p => quantileJump_measurePreserving (hp p))).comp hres
  have ha : ∀ᵐ u ∂tauProductLaw, ∀ p : S, leftVal p (u p) = 0 ∨ rightVal p (u p) = 0 := by
    apply ae_all_iff.mpr
    intro p
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure ↑unitInterval)) (p:ℕ)).quasiMeasurePreserving.ae
      (disjoint_vals (hp p))
  have he : {u | b * oddDivisorProduct w u true = a * oddDivisorProduct w u false}
      =ᵐ[tauProductLaw] f ⁻¹' ratioJumpEvent a b w := by
    filter_upwards [ha] with u hu
    change _ ↔ b * (∏ p : S, oddPart ((f u p).toNat+1)) =
      a * (∏ p : S, oddPart ((-f u p).toNat+1))
    have hl (p : S) : (-f u p).toNat = leftVal p (u p) := by
      change (-((rightVal p (u p) : ℤ) - leftVal p (u p))).toNat = _
      rcases hu p with h|h <;> omega
    have hr (p : S) : (f u p).toNat = rightVal p (u p) := by
      change ((rightVal p (u p) : ℤ) - leftVal p (u p)).toNat = _
      rcases hu p with h|h <;> omega
    simp only [hl,hr]
    change b * (∏ p ∈ S, oddPart (rightVal p (u p)+1)) =
      a * (∏ p ∈ S, oddPart (leftVal p (u p)+1)) ↔ _
    rw [Finset.prod_coe_sort S (fun p => oddPart (leftVal p (u p)+1)),
      Finset.prod_coe_sort S (fun p => oddPart (rightVal p (u p)+1))]
  have hm : MeasurableSet (ratioJumpEvent a b w) := Set.to_countable _ |>.measurableSet
  exact (measureReal_congr he).trans (congrArg ENNReal.toReal (hmap.measure_preimage hm.nullMeasurableSet))

-- The Euler-product identity used in the pinned TauSmoothClassSum is private.
private theorem tau_odd_prime_product {w d : ℕ} (hd : d ≠ 0) (hs : ∀ p ∈ d.primeFactors, p ≤ w) :
    oddPart (tau d) = ∏ p ∈ Nat.primesLE w, oddPart (d.factorization p + 1) := by
  have hmul (a b : ℕ) : oddPart (a*b) = oddPart a * oddPart b := Nat.ordCompl_mul a b 2
  have ho : oddPart 1 = 1 := by simp [oddPart]
  have hprod (s : Finset ℕ) (f : ℕ → ℕ) :
      oddPart (∏ p ∈ s, f p) = ∏ p ∈ s, oddPart (f p) := by
    induction s using Finset.induction_on with
    | empty => simp [ho]
    | @insert a s ha ih => rw [Finset.prod_insert ha,Finset.prod_insert ha,hmul,ih]
  have hsub : d.primeFactors ⊆ Nat.primesLE w := fun p hp =>
    Nat.mem_primesLE.mpr ⟨hs p hp,Nat.prime_of_mem_primeFactors hp⟩
  rw [tau,Nat.card_divisors hd,hprod]
  apply Finset.prod_subset hsub
  intro p _ hp
  have hz : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simpa only [hz,zero_add] using ho

private def state (w : ℕ) (j : ℕ × ℕ) : Nat.primesLE w → ℤ := fun p => pairValuation j.1 j.2 p


private theorem state_ratio_iff {a b w : ℕ} {j : ℕ × ℕ} (h : admissibleSmoothPair w j) :
    state w j ∈ ratioJumpEvent a b w ↔ oddMark a b j := by
  obtain ⟨h1,h2,hc,hs,ht⟩ := h
  have hv (p : Nat.primesLE w) :
      (-(pairValuation j.1 j.2 p)).toNat = j.1.factorization p ∧
      (pairValuation j.1 j.2 p).toNat = j.2.factorization p := by
    by_cases hpd : (p:ℕ) ∣ j.1
    · have hz := Nat.factorization_eq_zero_of_not_dvd (show ¬(p:ℕ) ∣ j.2 from
        fun he => Nat.not_coprime_of_dvd_of_dvd (Nat.one_lt_of_mem_primesLE p.2) hpd he hc)
      simp [pairValuation,hz]
    · simp [pairValuation,Nat.factorization_eq_zero_of_not_dvd hpd]
  change b * (∏ p : Nat.primesLE w, oddPart ((pairValuation j.1 j.2 p).toNat+1)) =
      a * (∏ p : Nat.primesLE w, oddPart ((-pairValuation j.1 j.2 p).toNat+1)) ↔ _
  simp only [fun p => (hv p).1,fun p => (hv p).2]
  rw [Finset.prod_coe_sort (Nat.primesLE w) (fun p => oddPart (j.1.factorization p+1)),
    Finset.prod_coe_sort (Nat.primesLE w) (fun p => oddPart (j.2.factorization p+1)),
    ← tau_odd_prime_product h1 hs,← tau_odd_prime_product h2 ht]
  rfl

theorem ratio_mass_error {a b w : ℕ} (hw : 0 < w) (J : Finset (ℕ × ℕ))
    (hJ : ∀ j ∈ J, admissibleSmoothPair w j) :
    |(∑ j ∈ J.filter (oddMark a b), smoothPairModelMass w j) - ratioConstant a b| ≤
      (1 - ∑ j ∈ J, smoothPairModelMass w j) + 2/(w:ℝ) := by
  classical
  let μ := independentJumpLaw .total (fun p : Nat.primesLE w => (p:ℕ))
  let probs (p : Nat.primesLE w) : IsProbabilityMeasure (jumpLaw .total ((p:ℕ):ℝ)⁻¹) :=
    jumpLaw_isProbability _ (by positivity) (by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast Nat.two_le_of_mem_primesLE p.2))
  let _ : IsProbabilityMeasure μ := by unfold μ independentJumpLaw; infer_instance
  let T := J.image (state w)
  let A := ratioJumpEvent a b w
  have inj : Set.InjOn (state w) J := fun i hi j hj hh =>
    admissible_pairValuation_injective (hJ i hi) (hJ j hj) hh
  have hT : μ.real (T:Set (Nat.primesLE w → ℤ)) = ∑ j ∈ J,smoothPairModelMass w j := by
    rw [← sum_measureReal_singleton,Finset.sum_image inj]
    rfl
  have hA : μ.real A = ratioCut a b w := (ratioCut_eq_jumpLaw a b w).symm
  have hAT : μ.real (A ∩ (T:Set _)) =
      ∑ j ∈ J, if oddMark a b j then smoothPairModelMass w j else 0 := by
    have hs : A ∩ (T:Set _) = ((T.filter (· ∈ A)):Set _) := by ext x; simp [and_comm]
    rw [hs,← sum_measureReal_singleton,Finset.sum_filter,Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro j hj
    have hh : state w j ∈ A ↔ oddMark a b j := state_ratio_iff (hJ j hj)
    simp only [hh]; rfl
  rw [sum_filter,← hAT,← hT]
  refine (abs_sub_le _ (μ.real A) _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono Set.inter_subset_left)),neg_sub]
    have hh := measureReal_sdiff (μ:=μ) (show A ∩ (T : Set _) ⊆ A from Set.inter_subset_left)
      (Set.to_countable _ |>.measurableSet)
    rw [← hh,← probReal_univ (μ:=μ),← measureReal_compl (μ:=μ) (T.measurableSet)]
    exact measureReal_mono (by intro x hx hmem; exact hx.2 ⟨hx.1,hmem⟩)
  · rw [hA,abs_sub_comm]
    exact ratio_truncation_error a b hw

end
end ElliottItem1
