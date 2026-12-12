import Item1.Model
import AllScalesEPSElliott.Applications.ShiftedPiltzPositivityHelpers

set_option autoImplicit false
set_option Elab.async false

namespace ElliottItem1

open AllScalesEPSElliott MeasureTheory Finset Filter Real
open scoped Classical

noncomputable section

private def forcingBox (a b p : ℕ) : Set ↑unitInterval :=
  if p = 3 then exactValSet 3 (a-1) true else
  if p = 5 then exactValSet 5 (b-1) false else neutralS p

private def boxCoordinate (B : Bool) (u : ℕ → ↑unitInterval) (p : ℕ) : ℕ :=
  oddPart (valuationQuantile p (if B then 1 - (u p : ℝ) else (u p : ℝ)) + 1)

private theorem oddPart_neutral {p : ℕ} (hp : 1 < p) {u : ↑unitInterval}
    (hu : u ∈ neutralS p) (B : Bool) :
    oddPart (valuationQuantile p (if B then 1 - (u : ℝ) else (u : ℝ)) + 1) = 1 := by
  have hv := neutralS_val hp hu B
  generalize valuationQuantile p _ = j at hv ⊢
  interval_cases j <;> norm_num [oddPart, Nat.prime_two.factorization_self]

theorem ratioConstant_pos {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (ha0 : 0 < a) (hb0 : 0 < b) : 0 < ratioConstant a b := by
  let μ := tauProductLaw
  let vol := (volume : Measure ↑unitInterval)
  let box := forcingBox a b
  let c₁ := vol.real (exactValSet 3 (a-1) true)
  let c₂ := vol.real (exactValSet 5 (b-1) false)
  let c₀ := c₁*c₂/6
  have spec₁ := exactValSet_spec (p:=3) (e:=a-1) (by decide) true
  have spec₂ := exactValSet_spec (p:=5) (e:=b-1) (by decide) false
  have hc : 0 < c₀ := div_pos (mul_pos spec₁.2.1 spec₂.2.1) (by norm_num)
  obtain ⟨w,hw,hw'⟩ : ∃ w : ℕ, 5 ≤ w ∧ 2/c₀ < (w:ℝ) := by
    apply Filter.Eventually.exists (f := atTop)
    filter_upwards [eventually_ge_atTop (5:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (2/c₀)]
      with n h₁ h₂ using ⟨h₁,h₂⟩
  let s := Nat.primesLE w
  have hp₃ : 3 ∈ s := Nat.mem_primesLE.mpr ⟨by omega, by decide⟩
  have hp₅ : 5 ∈ s := Nat.mem_primesLE.mpr ⟨hw, by decide⟩
  have hbox : ∀ p ∈ s, MeasurableSet (box p) := by
    intro p _
    by_cases h₃ : p = 3
    · simpa [box,forcingBox,h₃] using spec₁.1
    by_cases h₅ : p = 5
    · simpa [box,forcingBox,h₃,h₅] using spec₂.1
    · have hh : MeasurableSet (neutralS p) := by
        change MeasurableSet (Subtype.val ⁻¹' Set.Ioo ((p:ℝ)^2)⁻¹ (1-((p:ℝ)^2)⁻¹))
        exact measurable_subtype_coe measurableSet_Ioo
      simpa [box,forcingBox,h₃,h₅] using hh
  have hinc : Set.pi s box ⊆
      {u | b * oddDivisorProduct w u true = a * oddDivisorProduct w u false} := by
    intro u hu
    have h₃ := spec₁.2.2 (u 3) (by simpa [box,forcingBox] using hu 3 hp₃)
    have h₅ := spec₂.2.2 (u 5) (by simpa [box,forcingBox] using hu 5 hp₅)
    simp only [↓reduceIte] at h₃
    simp only [Bool.false_eq_true, ↓reduceIte] at h₅
    have ht₃ : boxCoordinate true u 3 = a := by
      simpa [boxCoordinate,h₃.1,show a-1+1=a by omega] using oddPart_of_odd ha
    have ht₅ : boxCoordinate false u 5 = b := by
      simpa [boxCoordinate,h₅.1,show b-1+1=b by omega] using oddPart_of_odd hb
    have hneutral (p : ℕ) (hp : p ∈ s) (h3 : p ≠ 3) (h5 : p ≠ 5) (B : Bool) :
        boxCoordinate B u p = 1 := by
      exact oddPart_neutral (Nat.one_lt_of_mem_primesLE hp)
        (by simpa [box,forcingBox,h3,h5] using hu p hp) B
    have hR : oddDivisorProduct w u true = a := by
      change ∏ p ∈ s, boxCoordinate true u p = _
      rw [← prod_erase_mul s _ hp₃,ht₃]
      have he : ∏ p ∈ s.erase 3, boxCoordinate true u p = 1 := by
        apply prod_eq_one
        intro p hp
        obtain ⟨h3,hps⟩ := mem_erase.mp hp
        by_cases h5 : p = 5
        · subst p
          simp [boxCoordinate,h₅.2,oddPart]
        exact hneutral p hps h3 h5 true
      rw [he,one_mul]
    have hL : oddDivisorProduct w u false = b := by
      change ∏ p ∈ s, boxCoordinate false u p = _
      rw [← prod_erase_mul s _ hp₅,ht₅]
      have he : ∏ p ∈ s.erase 5, boxCoordinate false u p = 1 := by
        apply prod_eq_one
        intro p hp
        obtain ⟨h5,hps⟩ := mem_erase.mp hp
        by_cases h3 : p = 3
        · subst p
          simp [boxCoordinate,h₃.2,oddPart]
        exact hneutral p hps h3 h5 false
      rw [he,one_mul]
    change b * oddDivisorProduct w u true = a * oddDivisorProduct w u false
    rw [hR,hL,mul_comm]
  have hlower := measureReal_mono (μ:=μ) hinc
  change μ.real (Set.pi s box) ≤ ratioCut a b w at hlower
  rw [Measure.real, Measure.infinitePi_pi _ hbox, ENNReal.toReal_prod] at hlower
  change (∏ p ∈ s,vol.real (box p)) ≤ ratioCut a b w at hlower
  have h₅' : 5 ∈ s.erase 3 := mem_erase.mpr ⟨by decide,hp₅⟩
  rw [← prod_erase_mul s (fun p => vol.real (box p)) hp₃,
    ← prod_erase_mul (s.erase 3) (fun p => vol.real (box p)) h₅'] at hlower
  have hc₁ : vol.real (box 3) = c₁ := by simp [c₁,box,forcingBox]
  have hc₂ : vol.real (box 5) = c₂ := by simp [c₂,box,forcingBox]
  rw [hc₁,hc₂] at hlower
  have hpos : (1/6:ℝ) ≤ ∏ p ∈ (s.erase 3).erase 5, vol.real (box p) := by
    convert prod_one_sub_two_div_sq_ge (S:=(s.erase 3).erase 5)
      (fun p hp => Nat.two_le_of_mem_primesLE (mem_erase.mp (mem_erase.mp hp).2).2) using 1
    apply prod_congr rfl
    intro p hp
    obtain ⟨h5,hp'⟩ := mem_erase.mp hp
    obtain ⟨h3,hs⟩ := mem_erase.mp hp'
    simpa [box,forcingBox,h3,h5] using neutralS_vol (Nat.two_le_of_mem_primesLE hs)
  have hlow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpos spec₂.2.1.le) spec₁.2.1.le
  have hbnd : c₀ ≤ ratioCut a b w := by unfold c₀; linarith only [hlower,hlow]
  have ht : 2/(w:ℝ) < c₀ := by
    rwa [div_lt_iff₀ (by positivity : 0 < (w:ℝ)), mul_comm, ← div_lt_iff₀ hc]
  have hlim := (abs_le.mp (ratio_truncation_error a b (show 0 < w by omega))).1
  linarith only [hbnd, ht, hlim]

end
end ElliottItem1
