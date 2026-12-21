import BesselSlope

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselIntegral

theorem exp_le_two_cosh (x : ℝ) : exp x ≤ 2 * cosh x := by
  rw [cosh_eq]
  linarith [exp_pos (-x)]

theorem cosh_order_bound {a ε : ℝ} (ha : 0 < a) (ha1 : a < 1) (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      cosh ((a - 1) * t) ≤ C * cosh (a * t) + ε * (cosh t * cosh (a * t)) := by
  have ht : Tendsto (fun t : ℝ => 2 * a * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity : 0 < 2 * a)
  have he : Tendsto (fun t : ℝ => 4 * exp (-(2 * a * t))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul 4
  obtain ⟨T, hT⟩ := eventually_atTop.mp (he.eventually (Iio_mem_nhds hε))
  refine ⟨exp T, exp_pos _, fun t ht0 => ?_⟩
  have hcosh : cosh ((a - 1) * t) ≤ exp ((1 - a) * t) := by
    rw [show (a - 1) * t = -((1 - a) * t) by ring, cosh_neg]
    simpa [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le) ht0)] using
      cosh_le_exp_abs ((1 - a) * t)
  by_cases htt : t < T
  · have hsmall : cosh ((a - 1) * t) ≤ exp T := hcosh.trans
      (exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le ht0]))
    have hx := le_mul_of_one_le_right (exp_pos T).le (one_le_cosh (a * t))
    have hnonneg : 0 ≤ ε * (cosh t * cosh (a * t)) := by positivity
    linarith
  · have hprod : exp t * exp (a * t) ≤ 4 * (cosh t * cosh (a * t)) := by
      nlinarith only [mul_le_mul (exp_le_two_cosh t) (exp_le_two_cosh (a * t))
        (exp_pos (a * t)).le (by positivity : 0 ≤ 2 * cosh t)]
    have htail : 4 * exp (-(2 * a * t)) < ε := hT t (le_of_not_gt htt)
    have hfactor : exp ((1 - a) * t) = exp (-(2 * a * t)) * (exp t * exp (a * t)) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    have hsmall : cosh ((a - 1) * t) ≤ ε * (cosh t * cosh (a * t)) := calc
      _ ≤ exp ((1 - a) * t) := hcosh
      _ = _ := hfactor
      _ ≤ exp (-(2 * a * t)) * (4 * (cosh t * cosh (a * t))) :=
        mul_le_mul_of_nonneg_left hprod (exp_pos _).le
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right htail.le
          (mul_nonneg (cosh_pos t).le (cosh_pos (a * t)).le)]
    have hnonneg : 0 ≤ exp T * cosh (a * t) := by positivity
    linarith

theorem logSlope_ge_order (a : ℝ) {u : ℝ} (hu : 0 < u) : a ≤ logSlope a u := by
  rw [logSlope_recurrence a hu]
  have h : 0 ≤ u * moment 0 (a - 1) u / moment 0 a u :=
    (div_pos (mul_pos hu (moment_zero_pos (a - 1) hu)) (moment_zero_pos a hu)).le
  linarith

theorem logSlope_upper_of_order_bound {a ε C u : ℝ} (hu : 0 < u)
    (h : ∀ t : ℝ, 0 ≤ t →
      cosh ((a - 1) * t) ≤ C * cosh (a * t) + ε * (cosh t * cosh (a * t))) :
    logSlope a u - a ≤ u * C + ε * logSlope a u := by
  have h0 := (integrable_kernel 0 a hu).const_mul C
  have h1 := (integrable_kernel 1 a hu).const_mul ε
  have hi := integral_mono_ae (integrable_kernel 0 (a - 1) hu) (h0.sub h1) (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have hh := mul_le_mul_of_nonneg_left (h t (mem_Ioi.mp ht).le) (exp_pos (-u * cosh t)).le
    simp only [Pi.sub_apply, kernel, pow_zero, pow_one, one_mul]
    linarith only [show exp (-u * cosh t) * cosh ((a - 1) * t) ≤
      C * (exp (-u * cosh t) * cosh (a * t)) -
        ε * (-cosh t * exp (-u * cosh t) * cosh (a * t)) by
      convert hh using 1
      ring])
  simp only [Pi.sub_apply] at hi
  rw [integral_sub h0 h1, integral_const_mul, integral_const_mul] at hi
  change moment 0 (a - 1) u ≤ C * moment 0 a u - ε * moment 1 a u at hi
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi hu.le)
    (moment_zero_pos a hu).le
  conv_lhs => rw [logSlope_recurrence a hu]
  rw [logSlope]
  linarith only [show u * moment 0 (a - 1) u / moment 0 a u ≤
    u * C + ε * (-u * moment 1 a u / moment 0 a u) by
    convert hdiv using 1
    field_simp [(moment_zero_pos a hu).ne']
    ring]

theorem tendsto_logSlope_pos_order {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (logSlope a) (𝓝[>] 0) (𝓝 a) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hb.trans_le (logSlope_ge_order a (mem_Ioi.mp hu))
  · intro b hb
    have hb0 : 0 < b := ha.trans hb
    let ε := (b - a) / (2 * b)
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨C, hC, hbound⟩ := cosh_order_bound ha ha1 hε
    have hlim : 0 < (b - a) / (2 * C) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hlim] with u hu
    have h1 := logSlope_upper_of_order_bound hu.1 hbound
    have h2 := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hu.2
    have hεb : ε * b = (b - a) / 2 := by
      dsimp [ε]
      field_simp
    have hε1 : ε < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    by_contra! hbad
    have hkey := mul_nonneg (sub_nonneg.mpr hε1.le) (sub_nonneg.mpr hbad)
    linarith

end BesselIntegral
