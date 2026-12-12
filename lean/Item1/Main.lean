import Item1.Band
import Item1.Gaussian
import Item1.Positivity
import Item1.Prefix
import Item1.Truncation
import ElliottCommunity108Assembly
import AllScalesEPSElliott.Stage2Elliott.StageOneHighFrequency
import AllScalesEPSElliott.Community.DischargedInputs
import AllScalesEPSElliott.LowFrequency.TauArithmeticUnsmoothing

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace ElliottItem1

open AllScalesEPSElliott ElliottCommunity108.Glue MeasureTheory Finset Filter Real
open scoped Classical SchwartzMap Topology

noncomputable section

private theorem normalize_count {N : ℕ} {x y A : ℝ} (hN : 0 < (N:ℝ))
    (h : |x-(N:ℝ)*y| ≤ A*N) : |x/N-y| ≤ A := by
  rw [show x/N-y = (x-(N:ℝ)*y)/N by field_simp, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  exact h

private theorem markedCount_cast (N a b w : ℕ) (T H : ℝ) (m : ℤ) :
    (markedCount a b w T H (fun j n => tauRoughDifference w n = m+tauClassShift j) N:ℂ) =
      markedDyadicCount N w (ratioClasses a b w T H) (fun j => m+tauClassShift j) := by
  unfold markedCount dyadicCount markedDyadicCount
  rw [← sum_boole]
  apply sum_congr rfl
  intro n _
  by_cases h : dyadicSmoothPair w n ∈ ratioClasses a b w T H <;> simp [h]

theorem marked_dyadic_estimates (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N)
      ∀ a b : ℕ, Odd a → Odd b →
        |(dyadicCount (fun n => oddMark a b (n,n+1)) N : ℝ)/N - ratioConstant a b| ≤ C/U^(5/8:ℝ) ∧
        ∀ m : ℤ,
          |(dyadicCount (ratioEvent a b m) N:ℝ)/N -
            ratioConstant a b*latticeGaussianMass U m| ≤ C/U^(5/8:ℝ) := by
  obtain ⟨c,hc,B,hB,hAP⟩ := stage1_high_frequency_from_stage2 hθ hV hMRT h007
  obtain ⟨η,heven,hone,hoff,_⟩ := exists_eps_cutoff
  obtain ⟨D,hD,hDel⟩ := marked_count_at_scale proved_mertens_input proved_smooth_number_tail_input
  obtain ⟨A,hA,hLow⟩ := low_frequency_and_mark_mass proved_fundamental_sieve_input
    proved_smooth_number_tail_input proved_mertens_input η (hone 0 (by norm_num)) hoff
  obtain ⟨C,hC,hModel⟩ := marked_gaussian_model hθ proved_mertens_input
  let F := 1+SchwartzMap.seminorm ℝ 0 0 η
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hFη (x : ℝ) : ‖1-η x‖ ≤ F := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖η x‖ := norm_sub_le ..
      _ ≤ _ := by rw [norm_one]; exact add_le_add_right (SchwartzMap.norm_le_seminorm ℝ η x) 1
  refine ⟨A+C+D+F*B,by positivity,?_⟩
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hAP,hDel,hLow,hModel,hut.eventually (tau_high_frequency_budget hc),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hut).eventually_gt_atTop 4,
    hut.eventually_ge_atTop (3:ℝ),eventually_ge_atTop (2:ℕ)] with N hap hd hlo hm hsave hR4 hu hN
  intro U a b ha hb
  let w := ⌊U⌋₊
  let R := U^(1/4:ℝ)
  let Q := U^(5/8:ℝ)
  let E := B*(N:ℝ)*exp (-c*sqrt U)
  let S := ratioClasses a b w (exp R) U
  let μ (j : ℕ × ℕ) := smoothPairModelMass w j
  let ρ := ratioConstant a b
  have hs : ∀ j ∈ S, admissibleSmoothPair w j := fun _ hj => ratioClass_admissible hj
  change 3 ≤ U at hu
  have hU : 1 ≤ U := by linarith
  have hw : 1 ≤ w := Nat.le_floor hU
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH := hlo S hs
  have hM0 := (hm a b).1
  change |(∑ j ∈ S, μ j)-ρ| ≤ C/Q at hM0
  have hMt := (hm a b).2
  constructor
  · let P (n : ℕ) := oddMark a b (n,n+1)
    let V : (ℕ × ℕ) → ℕ → Prop := fun _ _ => True
    have hDel' := hd a b P V
      (fun n hn h₀ h₁ => by
        have hne : n ≠ 0 := by have hh := (mem_Ico.mp hn).1; omega
        simpa only [P,V,and_true] using (oddMark_smooth (a:=a) (b:=b) hne h₀ h₁))
    have heq : markedCount a b w (exp R) U V N = dyadicCount (fun n => dyadicSmoothPair w n ∈ S) N := by
      simp only [markedCount,S,V,and_true]
    rw [heq] at hDel'
    have h0 := (abs_sub_le _ (dyadicCount (fun n => dyadicSmoothPair w n ∈ S) N:ℝ) _).trans
      (add_le_add hDel' hH.2)
    have h1 := mul_le_mul_of_nonneg_left hM0 hN0.le
    rw [← abs_of_nonneg hN0.le, ← abs_mul, mul_sub] at h1
    simp only [abs_of_nonneg hN0.le] at h1
    have hnorm := (abs_sub_le _ ((N:ℝ)*∑ j ∈ S, μ j) ((N:ℝ)*ρ)).trans (add_le_add h0 h1)
    apply normalize_count hN0
    apply hnorm.trans
    have hplus : 0 ≤ F*B*N/Q := by positivity
    change D*N/Q + A*N/Q + (N:ℝ)*(C/Q) ≤ ((A+C+D+F*B)/Q)*N
    linarith only [hplus,show ((A+C+D+F*B)/Q)*N = D*N/Q+A*N/Q+N*(C/Q)+F*B*N/Q by ring]
  · intro m
    let t (j : ℕ × ℕ) := m + tauClassShift j
    let V (j : ℕ × ℕ) (n : ℕ) := tauRoughDifference w n = t j
    have hDel' := hd a b (ratioEvent a b m) V
      (fun n hn h₀ h₁ => by
        have hne : n ≠ 0 := by have hh := (mem_Ico.mp hn).1; omega
        exact ratioEvent_smooth ha hb hne h₀ h₁ m)
    have hFsrc := sourceF Integration122.acceptedF η heven hoff hone hFη hN hw hR4 hU hE hF hap.2 S t
      hs (fun _ hj => ratioClass_bounds hj)
    have hfB : F*(S.card:ℝ)*U^2*E ≤ F*B*N/Q := by
      have hh : (S.card:ℝ) ≤ (exp R)^2 := ratioClass_card (exp_pos _).le
      calc
        _ ≤ F*(exp R)^2*U^2*E := by gcongr
        _ = F*(B*N)*((exp R)^2*U^2*exp (-c*sqrt U)) := by dsimp [E]; ring
        _ ≤ F*(B*N)*(1/Q) := mul_le_mul_of_nonneg_left hsave (by positivity)
        _ = _ := by ring
    let Ms := ∑ j ∈ S, μ j*latticeGaussianMass U (t j)
    let g := latticeGaussianMass U m
    have hmerge := markedDyadicMerge N w S t η R U _ _ (hFsrc.trans hfB) (hH.1 t)
    rw [← markedCount_cast N a b w (exp R) U m] at hmerge
    have hcast : (∑ j ∈ S, (smoothPairModelMass w j:ℂ)*(latticeGaussianMass U (t j):ℂ)) =
      (Ms:ℂ) := by unfold Ms μ; push_cast; rfl
    rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmerge
    change |(markedCount a b w (exp R) U V N:ℝ) - N*Ms| ≤ F*B*N/Q+A*N/Q at hmerge
    have hMt' : |Ms-ρ*g| ≤ C/Q := hMt m
    have h1 := mul_le_mul_of_nonneg_left hMt' hN0.le
    rw [← abs_of_nonneg hN0.le, ← abs_mul, mul_sub] at h1
    simp only [abs_of_nonneg hN0.le] at h1
    have h2 := (abs_sub_le _ (markedCount a b w (exp R) U V N:ℝ) ((N:ℝ)*Ms)).trans
      (add_le_add hDel' hmerge)
    have hnorm := (abs_sub_le _ ((N:ℝ)*Ms) ((N:ℝ)*(ρ*g))).trans (add_le_add h2 h1)
    apply normalize_count hN0
    apply hnorm.trans_eq
    change D*N/Q + (F*B*N/Q+A*N/Q) + (N:ℝ)*(C/Q) = ((A+C+D+F*B)/Q)*N
    ring

/-- Conditional all-scales local limit for adjacent divisor ratios, including
identification of the positive leading coefficient as an ordinary natural density. -/
theorem adjacent_divisor_ratio (hθ : ModFiveThetaInput)
    (hV : ColemanVKPrimeSumInput) (hMRT : MRTShortExponentialInput)
    (h007 : OpenAI007WordwiseTraceAndCutInput)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hoa : Odd a) (hob : Odd b) (_hab : a.Coprime b) :
    ∃ c > (0:ℝ), Tendsto (fun X : ℝ => (prefixCount (fun n => oddMark a b (n,n+1)) X:ℝ)/X) atTop (𝓝 c) ∧
      ∃ C > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ m : ℤ, let U := log (log X)
        |(prefixCount (ratioEvent a b m) X:ℝ)/X - c*latticeGaussianMass U m| ≤ C/U^(5/8:ℝ) := by
  let ρ := ratioConstant a b
  have hp := ratioConstant_pos hoa hob ha hb
  obtain ⟨C,hC,h⟩ := marked_dyadic_estimates hθ hV hMRT h007
  refine ⟨ρ,hp,?_,?_⟩
  · apply prefix_density_of_dyadic
    have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/8)).comp
      ((tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have hc := (tendsto_inv_atTop_zero.comp ht).const_mul C
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h, Metric.tendsto_nhds.mp hc ε hε] with N hN herr
    simp only [Real.dist_eq, mul_zero, sub_zero, Function.comp_apply] at herr
    rw [Real.dist_eq]
    exact ((hN a b hoa hob).1).trans_lt ((le_abs_self _).trans_lt (by simpa only [div_eq_mul_inv] using herr))
  · apply prefix_predicate_of_dyadic_gaussian (ratioEvent a b) id (fun _ => ρ)
      (fun _ => hp.le) (fun _ => ratioConstant_le_one a b)
    exact ⟨C,hC,h.mono (fun _ hN => (hN a b hoa hob).2)⟩

end
end ElliottItem1
