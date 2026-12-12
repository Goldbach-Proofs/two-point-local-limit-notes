import Item1.Counts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

namespace ElliottItem1

open AllScalesEPSElliott Finset Filter Real
open scoped Classical

noncomputable section

def markedCount (a b w : ℕ) (T H : ℝ) (Q : (ℕ × ℕ) → ℕ → Prop) (N : ℕ) : ℕ :=
  dyadicCount (fun n => dyadicSmoothPair w n ∈ ratioClasses a b w T H ∧ Q (dyadicSmoothPair w n) n) N

private theorem marked_mem_iff {a b w n : ℕ} {T H : ℝ} (hn : 0 < n)
    (hA : (smoothPart w n : ℝ) ≤ T ∧ (smoothPart w (n+1) : ℝ) ≤ T)
    (hF : (tau (smoothPart w n) : ℝ) ≤ H ∧ (tau (smoothPart w (n+1)) : ℝ) ≤ H) :
    dyadicSmoothPair w n ∈ ratioClasses a b w T H ↔ oddMark a b (dyadicSmoothPair w n) := by
  have ha := dyadicSmoothPair_admissible (z:=w) hn
  have h₁ : 1 ≤ (dyadicSmoothPair w n).1 := Nat.pos_of_ne_zero ha.1
  have h₂ : 1 ≤ (dyadicSmoothPair w n).2 := Nat.pos_of_ne_zero ha.2.1
  have hT₁ : (dyadicSmoothPair w n).1 ≤ ⌊T⌋₊ := Nat.le_floor hA.1
  have hT₂ : (dyadicSmoothPair w n).2 ≤ ⌊T⌋₊ := Nat.le_floor hA.2
  have hH₁ : (tau (dyadicSmoothPair w n).1 : ℝ) ≤ H := hF.1
  have hH₂ : (tau (dyadicSmoothPair w n).2 : ℝ) ≤ H := hF.2
  simp only [ratioClasses, tauRetainedPairs, mem_filter, mem_product, mem_Icc,
    h₁, h₂, hT₁, hT₂, ha, hH₁, hH₂, true_and, and_self]

/-- The three exceptional sets have no dependence on the mark or the integer
centre, so the same estimate applies to the ratio count and to the density count. -/
private theorem marked_count_reduction (hM : MertensInput) (hR : SmoothNumberTailInput) :
    ∃ B > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ w : ℕ in atTop,
      ∀ (N a b : ℕ) (T H : ℝ), 0 < N → 2 ≤ w → (w:ℝ) ≤ T → T ≤ 2*N+1 → 0 < H →
      ∀ (P : ℕ → Prop) (Q : (ℕ × ℕ) → ℕ → Prop),
        (∀ n ∈ Ico N (2*N), Squarefree (roughPart w n) → Squarefree (roughPart w (n+1)) →
          (P n ↔ oddMark a b (dyadicSmoothPair w n) ∧ Q (dyadicSmoothPair w n) n)) →
        |(dyadicCount P N : ℝ) - markedCount a b w T H Q N| ≤
          4*N/w + B*(2*N+1)*exp (-c*log T/log w) + 4*D*N*log w/H := by
  obtain ⟨B,hB,c,hc,hsize⟩ := global_smooth_deletion hR
  obtain ⟨D,hD,hdiv⟩ := smooth_tau_truncation hM
  refine ⟨B,hB,c,hc,D,hD,hdiv.mono ?_⟩
  intro w hw N a b T H hN hw2 hwT hT hH P Q hagree
  let I := Ico N (2*N)
  let S := I.filter P
  let P' := I.filter (fun n => dyadicSmoothPair w n ∈ ratioClasses a b w T H ∧ Q (dyadicSmoothPair w n) n)
  let R := I.filter (fun n => ¬Squarefree (roughPart w n) ∨ ¬Squarefree (roughPart w (n+1)))
  let A := smoothExceptional (2*N) w T
  let F := I.filter (fun n => H < (tau (smoothPart w n):ℝ) ∨ H < (tau (smoothPart w (n+1)):ℝ))
  let E := (R ∪ A) ∪ F
  have agree (n : ℕ) (hn : n ∈ I) (hne : n ∉ E) : n ∈ S ↔ n ∈ P' := by
    have hi := mem_Ico.mp hn
    have hn0 := hN.trans_le hi.1
    have hbad : n ∉ R ∧ n ∉ A ∧ n ∉ F := by simpa [E, or_assoc] using hne
    have hR' : Squarefree (roughPart w n) ∧ Squarefree (roughPart w (n+1)) := by
      simpa [R, hn] using hbad.1
    have hn1 : n ∈ Icc 1 (2*N) := mem_Icc.mpr ⟨hn0, hi.2.le⟩
    have hA' : (smoothPart w n:ℝ) ≤ T ∧ (smoothPart w (n+1):ℝ) ≤ T := by
      simpa [A, smoothExceptional, hn1] using hbad.2.1
    have hF' : (tau (smoothPart w n):ℝ) ≤ H ∧ (tau (smoothPart w (n+1)):ℝ) ≤ H := by
      simpa [F, hn] using hbad.2.2
    simpa only [S, P', mem_filter, hn, true_and, marked_mem_iff hn0 hA' hF'] using
      (hagree n hn hR'.1 hR'.2)
  have sub (S' T' : Finset ℕ) (hi : S' ⊆ I)
      (h : ∀ n ∈ I, n ∉ E → n ∈ S' → n ∈ T') : (S'.card:ℝ) ≤ (T'.card:ℝ)+E.card := by
    have hsub : S' ⊆ T' ∪ E := fun n hn =>
      if he : n ∈ E then mem_union_right _ he else mem_union_left _ (h n (hi hn) he hn)
    exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
  have hl := sub S P' (filter_subset _ _) (fun n hn he => (agree n hn he).mp)
  have hr := sub P' S (filter_subset _ _) (fun n hn he => (agree n hn he).mpr)
  have hs := hsize (2*N) w T hw2 hwT (by simpa using hT)
  change (A.card:ℝ) ≤ _ at hs
  have hrough := rough_squarefree_dyadic_exception (w:=w) hN (by omega)
  change (R.card:ℝ) ≤ _ at hrough
  have hfst := hw (2*N) H hH
  let Hset := (range (2*N)).filter (fun k => H < (tau (smoothPart w (k+1)):ℝ))
  change (Hset.card:ℝ) ≤ _ at hfst
  have hsh : F.card ≤ Hset.card + Hset.card := tau_shifted_divisor_tail w N hN H
  have hsum : E.card ≤ R.card+A.card+F.card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have hh : (E.card:ℝ) ≤ R.card+(A.card:ℝ)+(F.card:ℝ) := by exact_mod_cast hsum
  have hsh' : (F.card:ℝ) ≤ Hset.card+(Hset.card:ℝ) := by exact_mod_cast hsh
  push_cast at hfst hs
  have hsEq : dyadicCount P N = S.card := by
    unfold dyadicCount
    apply congrArg Finset.card
    ext n
    simp [S,I]
  have hpEq : markedCount a b w T H Q N = P'.card := by
    unfold markedCount dyadicCount
    apply congrArg Finset.card
    ext n
    simp [P',I]
  rw [hsEq,hpEq]
  rw [abs_le]
  rw [show 4*D*N*log w/H = 2*(D*(2*N)*log w/H) by ring]
  constructor <;> linarith only [hh,hsh',hl,hr,hfst,hs,hrough]

theorem marked_count_at_scale (hM : MertensInput) (hR : SmoothNumberTailInput) :
    ∃ K > (0:ℝ), ∀ᶠ N : ℕ in atTop, let U := log (log N); let R := U^(1/4:ℝ)
      let w := ⌊U⌋₊; ∀ a b (P : ℕ → Prop) (Q : (ℕ × ℕ) → ℕ → Prop),
        (∀ n ∈ Ico N (2*N), Squarefree (roughPart w n) → Squarefree (roughPart w (n+1)) →
          (P n ↔ oddMark a b (dyadicSmoothPair w n) ∧ Q (dyadicSmoothPair w n) n)) →
        |(dyadicCount P N:ℝ) - markedCount a b w (exp R) U Q N| ≤ K*N/U^(5/8:ℝ) := by
  obtain ⟨B,hB,c,hc,D,hD,H⟩ := marked_count_reduction hM hR
  refine ⟨8+3*B+4*D,by positivity,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hut := (tendsto_log_atTop.comp tendsto_log_atTop).comp hnat
  filter_upwards [hut.eventually (tendsto_nat_floor_atTop.eventually H),hut.eventually (tau_tail_scales hc),
    hut.eventually tau_class_budget_scales,hut.eventually_ge_atTop 3,eventually_ge_atTop (2:ℕ)]
    with N h hx hs hU hN
  intro U R w a b P p hagree
  let Q := U^(5/8:ℝ)
  change (3:ℝ) ≤ U at hU
  have hu1 : 1 ≤ U := by linarith only [hU]
  have hu := zero_lt_one.trans_le hu1
  have hw2 : 2 ≤ w := Nat.le_floor (show (2:ℝ) ≤ U by linarith only [hU])
  have hn : 0 < N := by omega
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast hN
  have hUlog := log_le_self (log_pos hN1).le
  change U ≤ log N at hUlog
  have hR : R ≤ U := rpow_le_self_of_one_le hu1 (by norm_num)
  have hTR : exp R ≤ N := (exp_le_exp.mpr (hR.trans hUlog)).trans_eq (exp_log (zero_lt_one.trans hN1))
  obtain ⟨hwT,htail,hdiv⟩ := hx
  have hUQ : 1/U ≤ 1/Q := one_div_le_one_div_of_le (rpow_pos_of_pos hu _)
    (rpow_le_self_of_one_le hu1 (by norm_num))
  have hfrac := hs.2.2.2.2.2
  change 2/(w:ℝ) ≤ 4/Q at hfrac
  have HN := h N a b (exp R) U hn hw2 hwT (by linarith only [hTR,hN1]) hu P p hagree
  change exp (-c*log (exp R)/log w) ≤ 1/U at htail
  change log w/U ≤ 1/Q at hdiv
  have h1 := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 2*(N:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (htail.trans hUQ) (show 0 ≤ B*(2*(N:ℝ)+1) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 4*D*N by positivity)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1.le hB.le)
    (show 0 ≤ 1/Q by dsimp [Q]; positivity)
  apply HN.trans
  change 4*N/w+B*(2*N+1)*exp (-c*log (exp R)/log w)+4*D*N*log w/U ≤ _ / Q
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

end
end ElliottItem1
