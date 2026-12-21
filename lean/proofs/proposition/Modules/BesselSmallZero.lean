import BesselSmallPositive

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselIntegral

theorem zero_order_sinh_integral {u : ℝ} (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), u * sinh t * exp (-u * cosh t)) = exp (-u) := by
  let f : ℝ → ℝ := fun t => -exp (-u * cosh t)
  let d : ℝ → ℝ := fun t => u * sinh t * exp (-u * cosh t)
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    convert (((hasDerivAt_cosh t).const_mul (-u)).exp).neg using 1
    simp only [d]
    ring
  have hdint : IntegrableOn d (Ioi 0) := by
    apply ((integrable_kernel 1 0 hu).norm.const_mul u).mono'
    · have hc : Continuous d := by unfold d; fun_prop
      exact hc.aestronglyMeasurable
    · apply Eventually.of_forall
      intro t
      simp only [d, kernel, zero_mul, cosh_zero, mul_one, pow_one, Real.norm_eq_abs,
        abs_neg, abs_mul, abs_of_pos hu, abs_of_pos (cosh_pos _), abs_of_pos (exp_pos _)]
      calc
        _ ≤ u * cosh t * exp (-u * cosh t) := by
          gcongr
          exact abs_sinh_le_cosh t
        _ = _ := by ring
  have htop : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_majorant_zero 0 0 hu)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [f, kernel] using norm_kernel_le_majorant 0 0 hu le_rfl ht
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (fun t _ => hd t)
    hdint htop
  simpa [d, f] using hh

theorem logSlope_zero_upper {u : ℝ} (hu : 0 < u) :
    logSlope 0 u ≤ u + (moment 0 0 u)⁻¹ := by
  let f : ℝ → ℝ := fun t => u * sinh t * exp (-u * cosh t)
  have hf : IntegrableOn f (Ioi 0) := by
    apply Integrable.mono' ((integrable_kernel 1 0 hu).norm.const_mul u)
    · have hc : Continuous f := by unfold f; fun_prop
      exact hc.aestronglyMeasurable
    · apply Eventually.of_forall
      intro t
      simp only [f, kernel, zero_mul, cosh_zero, mul_one, pow_one, Real.norm_eq_abs,
        abs_neg, abs_mul, abs_of_pos hu, abs_of_pos (cosh_pos _), abs_of_pos (exp_pos _)]
      calc
        _ ≤ u * cosh t * exp (-u * cosh t) := by
          gcongr
          exact abs_sinh_le_cosh t
        _ = _ := by ring
  have h0 := (integrable_kernel 0 0 hu).const_mul u
  have h1 := (integrable_kernel 1 0 hu).const_mul (-u)
  have hi := integral_mono_ae h1 (hf.add h0) (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have hcosh : cosh t ≤ sinh t + 1 := by
      rw [cosh_eq, sinh_eq]
      have he : exp (-t) ≤ 1 := by
        rw [← exp_zero]
        exact exp_le_exp.mpr (neg_nonpos.mpr (mem_Ioi.mp ht).le)
      linarith
    simp only [Pi.add_apply, kernel, f, pow_zero, pow_one, zero_mul, cosh_zero, one_mul, mul_one]
    nlinarith only [mul_le_mul_of_nonneg_right hcosh (mul_pos hu (exp_pos (-u * cosh t))).le])
  simp only [Pi.add_apply] at hi
  rw [integral_add hf h0, integral_const_mul, integral_const_mul] at hi
  have hfval : (∫ t in Ioi (0 : ℝ), f t) = exp (-u) := zero_order_sinh_integral hu
  rw [hfval] at hi
  change -u * moment 1 0 u ≤ exp (-u) + u * moment 0 0 u at hi
  have hone : exp (-u) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (neg_nonpos.mpr hu.le)
  rw [logSlope, div_le_iff₀ (moment_zero_pos 0 hu)]
  rw [add_mul, inv_mul_cancel₀ (moment_zero_pos 0 hu).ne']
  linarith

theorem moment_zero_zero_diverges : Tendsto (moment 0 0) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let R := (|b| + 1) / exp (-1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hδ : 0 < (cosh R)⁻¹ := inv_pos.mpr (cosh_pos R)
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
  have hui := integrable_kernel 0 0 hu.1
  have hsub : Ioc (0 : ℝ) R ⊆ Ioi 0 := fun _ ht => ht.1
  have hlower : R * exp (-1) ≤ ∫ t in Ioc (0 : ℝ) R, kernel 0 0 u t := by
    rw [← show (∫ _ in Ioc (0 : ℝ) R, exp (-1)) = R * exp (-1) by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hR.le, sub_zero]]
    apply integral_mono_ae ((integrableOn_const (C := exp (-1)) (by simp)).mono_set Subset.rfl)
      (hui.mono_set hsub)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := R))] with t ht
    simp only [kernel, pow_zero, zero_mul, cosh_zero, one_mul, mul_one]
    apply exp_le_exp.mpr
    have hc : cosh t ≤ cosh R := by
      rw [Real.cosh_le_cosh]
      simpa [abs_of_nonneg ht.1.le, abs_of_nonneg hR.le] using ht.2
    have huc : u * cosh R ≤ 1 := by
      calc
        _ ≤ (cosh R)⁻¹ * cosh R := mul_le_mul_of_nonneg_right hu.2.le (cosh_pos R).le
        _ = _ := inv_mul_cancel₀ (cosh_pos R).ne'
    linarith [mul_le_mul_of_nonneg_left hc hu.1.le]
  have hle : (∫ t in Ioc (0 : ℝ) R, kernel 0 0 u t) ≤ moment 0 0 u :=
    setIntegral_mono_set hui (Eventually.of_forall fun t => by simp [kernel, (exp_pos _).le])
      (Eventually.of_forall hsub)
  have hvalue : R * exp (-1) = |b| + 1 := by
    dsimp [R]
    exact div_mul_cancel₀ _ (exp_pos _).ne'
  linarith [le_abs_self b]

theorem tendsto_logSlope_zero_order : Tendsto (logSlope 0) (𝓝[>] 0) (𝓝 0) := by
  have hinv := moment_zero_zero_diverges.inv_tendsto_atTop
  have ht : Tendsto (fun u : ℝ => u + (moment 0 0 u)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt |>.add hinv
  apply squeeze_zero' ?_ ?_ ht
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (mem_Ioi.mp hu).le.trans (logSlope_ge 0 (mem_Ioi.mp hu))
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact logSlope_zero_upper (mem_Ioi.mp hu)

theorem tendsto_logSlope_order {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (logSlope a) (𝓝[>] 0) (𝓝 a) := by
  rcases ha.eq_or_lt with rfl | ha
  · exact tendsto_logSlope_zero_order
  · exact tendsto_logSlope_pos_order ha ha1

end BesselIntegral
