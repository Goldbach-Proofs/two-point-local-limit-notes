import TwoPointUnconditional

/-! Identify the *same* probability in the density, absolute and relative laws. -/
set_option autoImplicit false
set_option Elab.async false
namespace ElliottItem1
open AllScalesEPSElliott AllScalesEPSElliott.Community Filter Real MeasureTheory
open scoped Classical Topology

theorem ratio_density_model (a b : ℕ) (hoa : Odd a) (hob : Odd b) :
    Tendsto (fun X : ℝ =>
      (prefixCount (fun n => oddMark a b (n,n+1)) X : ℝ)/X) atTop
        (𝓝 (tauProductLaw.real (ratioModelEvent a b))) := by
  obtain ⟨C,_,h⟩ := marked_dyadic_estimates proved_mod_five_theta_input
    proved_coleman_vk_input proved_mrt_short_exp_input proved_oai007_input
  apply prefix_density_of_dyadic
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/8)).comp
    ((tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hc := (tendsto_inv_atTop_zero.comp ht).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, Metric.tendsto_nhds.mp hc ε hε] with N hN herr
  simp only [Real.dist_eq, mul_zero, sub_zero, Function.comp_apply] at herr
  rw [Real.dist_eq]
  exact ((hN a b hoa hob).1).trans_lt ((le_abs_self _).trans_lt
    (by simpa only [div_eq_mul_inv] using herr))

theorem adjacent_divisor_ratio_with_probability
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hoa : Odd a) (hob : Odd b) (hab : a.Coprime b) :
    let c := tauProductLaw.real (ratioModelEvent a b)
    0 < c ∧
    Tendsto (fun X : ℝ => (prefixCount (fun n => oddMark a b (n,n+1)) X : ℝ)/X)
      atTop (𝓝 c) ∧
    (∃ C > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ m : ℤ, let U := log (log X)
      |(prefixCount (ratioEvent a b m) X : ℝ)/X - c*latticeGaussianMass U m| ≤
        C/U^(5/8:ℝ)) ∧
    (∃ D > (0:ℝ), ∀ᶠ X : ℝ in atTop, let U := log (log X)
      ∀ (δ : ℝ) (m : ℤ), 0 < δ → δ < 1/8 →
        (m:ℝ)^2/(4*U) ≤ (1/8-δ)*log U →
        |((prefixCount (ratioEvent a b m) X:ℝ)/X)/(c*latticeGaussianMass U m) - 1| ≤ D/U^δ) := by
  have hm := ratio_density_model a b hoa hob
  obtain ⟨c,hc,hd,habs⟩ := adjacent_divisor_ratio_unconditional a b ha hb hoa hob hab
  obtain ⟨d,_,hd',hrel⟩ := adjacent_divisor_ratio_central_unconditional a b ha hb hoa hob hab
  have heq := tendsto_nhds_unique hd hm
  have heq' := tendsto_nhds_unique hd' hm
  rw [heq] at hc habs
  rw [heq'] at hrel
  exact ⟨hc,hm,habs,hrel⟩

#print axioms ratio_density_model
#print axioms adjacent_divisor_ratio_with_probability
end ElliottItem1
