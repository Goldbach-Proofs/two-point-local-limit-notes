import Item1.Counts
import AllScalesEPSElliott.Assembly.PrefixLocalLimit

set_option autoImplicit false
set_option Elab.async false

namespace ElliottItem1

open AllScalesEPSElliott Finset Filter Real
open scoped Classical Topology

noncomputable section

private def encode (P : ℕ → Prop) (k : ℤ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, (k.natAbs + if P j then 0 else 1)

private theorem encode_diff (P : ℕ → Prop) (k : ℤ) (n : ℕ) :
    ((encode P k (n+1) : ℕ) : ℤ) - encode P k n = (k.natAbs : ℤ) ↔ P n := by
  simp only [encode, sum_range_succ, Nat.cast_add, add_sub_cancel_left]
  by_cases hp : P n <;> simp [hp]

private theorem gaussian_abs (u : ℝ) (m : ℤ) :
    latticeGaussianMass u (m.natAbs : ℤ) = latticeGaussianMass u m := by
  simp [latticeGaussianMass, Int.cast_abs, sq_abs]

/-- Reuse the integer-to-real prefix transfer for literal predicates by encoding
them as prescribed consecutive differences. The Gaussian depends on the square
of the target, so choosing a nonnegative target for the encoding is harmless. -/
theorem prefix_predicate_of_dyadic_gaussian {ι : Type*} (P : ι → ℕ → Prop)
    (m : ι → ℤ) (d : ι → ℝ) (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i ≤ 1)
    (hd : ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ i, let u := log (log N)
      |(dyadicCount (P i) N : ℝ)/N - d i*latticeGaussianMass u (m i)| ≤ C/u^(5/8:ℝ)) :
    ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ i, let u := log (log X)
      |(prefixCount (P i) X : ℝ)/X - d i*latticeGaussianMass u (m i)| ≤ C/u^(5/8:ℝ) := by
  have hi (N : ℕ) (i : ι) :
      integerDyadicDiffCount N (encode (P i) (m i)) (m i).natAbs = dyadicCount (P i) N := by
    unfold integerDyadicDiffCount dyadicCount
    simp only [encode_diff]
  have hp (X : ℝ) (i : ι) :
      countDiff (encode (P i) (m i)) X (m i).natAbs = prefixCount (P i) X := by
    unfold countDiff prefixCount
    simp only [encode_diff]
  obtain ⟨C,hC,h⟩ := hd
  have hh := prefix_family_of_dyadic_gaussian (fun i => encode (P i) (m i))
    (fun i => (m i).natAbs) d hd₀ hd₁ ⟨C,hC,by simpa only [hi,gaussian_abs] using h⟩
  simpa only [hp, gaussianDensity, gaussian_abs] using hh

private theorem dyadic_rounding {x : ℝ} (hx : 1 ≤ x) (f : ℕ → ℕ) (m : ℤ) :
    |(dyadicDiffCount f m x:ℝ) - integerDyadicDiffCount ⌈x⌉₊ f m| ≤ 1 := by
  let N := ⌈x⌉₊
  let A := ((Icc 1 ⌊2*x⌋₊).filter fun (n : ℕ) =>
    x ≤ n ∧ (n:ℝ) < 2*x ∧ (f (n+1):ℤ)-f n = m)
  let B := (Ico N (2*N)).filter fun n => (f (n+1):ℤ)-f n = m
  have hxN : x ≤ (N:ℝ) := Nat.le_ceil _
  have hN : (N:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith)
  have hsub : A ⊆ B := by
    intro n hn
    obtain ⟨_,hx',h₂,hm⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.ceil_le.mpr hx', by exact_mod_cast (show (n:ℝ)<2*N by linarith)⟩,hm⟩
  have hmissing : B \ A ⊆ {2*N-1} := by
    intro n hn
    obtain ⟨hB,hA⟩ := mem_sdiff.mp hn
    obtain ⟨hi,hm⟩ := mem_filter.mp hB
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
    have hxn := hxN.trans (Nat.cast_le.mpr hlo)
    have hn : 2*x ≤ n := le_of_not_gt fun hh => hA (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by exact_mod_cast hx.trans hxn, Nat.le_floor hh.le⟩, hxn,hh,hm⟩)
    have htail : 2*N < n+2 := by exact_mod_cast (show 2*(N:ℝ)<n+2 by linarith)
    exact mem_singleton.mpr (by omega)
  have hh := card_le_card hmissing
  rw [card_sdiff_of_subset hsub, card_singleton] at hh
  change |(A.card:ℝ) - B.card| ≤ 1
  rw [abs_sub_comm, ← Nat.cast_sub (card_le_card hsub), abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hh


/-- Transfer a dyadic density to the ordinary prefix with real cutoff. -/
theorem prefix_density_of_dyadic (P : ℕ → Prop) (c : ℝ)
    (hd : Tendsto (fun N : ℕ => (dyadicCount P N : ℝ)/N) atTop (𝓝 c)) :
    Tendsto (fun X : ℝ => (prefixCount P X : ℝ)/X) atTop (𝓝 c) := by
  let f := encode P 0
  have ht (n : ℕ) : (f (n+1):ℤ)-f n = 0 ↔ P n := by
    simpa only [Int.natAbs_zero, Nat.cast_zero] using encode_diff P 0 n
  have hi (N : ℕ) : integerDyadicDiffCount N f 0 = dyadicCount P N := by
    simp only [integerDyadicDiffCount, dyadicCount, ht]
  have hp (X : ℝ) : countDiff f X 0 = prefixCount P X := by
    simp only [countDiff, prefixCount, ht]
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hd (ε/8) (by positivity))
  have hst := tendsto_sqrt_atTop.atTop_div_const (by norm_num : (0:ℝ)<2)
  filter_upwards [eventually_ge_atTop (16:ℝ), hst.eventually_ge_atTop (N₀:ℝ),
    hst.eventually_ge_atTop (4*(1+|c|)/ε),
    tendsto_sqrt_atTop.eventually_gt_atTop (2*(2+|c|)/ε)]
    with X hX hcut hlarge herr
  have hX0 : 0 < X := by linarith
  have hs : 0 < sqrt X := sqrt_pos.mpr hX0
  have hs1 : 1 ≤ sqrt X := one_le_sqrt.mpr (by linarith)
  have hblock (x : ℝ) (hx : x ∈ Set.Icc (√X/2) (X/2)) :
      |(dyadicDiffCount f 0 x : ℝ)-x*c| ≤ x*(ε/2) := by
    have hx1 : 1 ≤ x := by
      nlinarith only [hx.1, Real.sq_sqrt hX0.le, hX, Real.sqrt_nonneg X]
    let N := ⌈x⌉₊
    have hxN : x ≤ (N:ℝ) := Nat.le_ceil x
    have hNlt : (N:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith)
    have hN0 : 0 < (N:ℝ) := by linarith
    have hNcut : N₀ ≤ N := by exact_mod_cast (hcut.trans (hx.1.trans hxN))
    have hd' := hN₀ N hNcut
    change dist ((dyadicCount P N:ℝ)/N) c < ε/8 at hd'
    rw [← hi, Real.dist_eq,
      show (integerDyadicDiffCount N f 0:ℝ)/N-c =
        ((integerDyadicDiffCount N f 0:ℝ)-(N:ℝ)*c)/N by field_simp,
      abs_div,abs_of_pos hN0,div_lt_iff₀ hN0] at hd'
    have hlast : |(N:ℝ)*c-x*c| ≤ |c| := by
      rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxN)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have hround := dyadic_rounding hx1 f 0
    have hlarge' := (div_le_iff₀ hε).mp (hlarge.trans hx.1)
    have hmul : ε/8*(N:ℝ) ≤ ε/8*(2*x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact (abs_sub_le _ (integerDyadicDiffCount N f 0:ℝ) _).trans
      ((add_le_add hround ((abs_sub_le _ ((N:ℝ)*c) _).trans (add_le_add hd'.le hlast))).trans
        (by linarith only [hlarge',hmul]))
  have h := countDiff_of_dyadic (D:=c) (E:=ε/2) (by linarith only [hX])
    (by positivity) f 0 hblock
  rw [hp] at h
  change dist ((prefixCount P X:ℝ)/X) c < ε
  rw [Real.dist_eq,show (prefixCount P X:ℝ)/X-c = ((prefixCount P X:ℝ)-X*c)/X by field_simp,
    abs_div,abs_of_pos hX0,div_lt_iff₀ hX0]
  have hh := (div_lt_iff₀ hε).mp herr
  have hm := mul_lt_mul_of_pos_right hh hs
  rw [show sqrt X * ε * sqrt X = ε*X by
    calc
      _ = ε*(sqrt X)^2 := by ring
      _ = _ := by rw [sq_sqrt hX0.le]] at hm
  exact h.trans_lt (by nlinarith only [hm, hs1])

end
end ElliottItem1
