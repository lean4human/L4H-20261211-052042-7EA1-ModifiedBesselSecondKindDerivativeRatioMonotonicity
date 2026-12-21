import BesselSmallZero

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselIntegral

noncomputable def weight (p : ℝ → ℝ) (u : ℝ) : ℝ := exp (-(∫ t in (1 : ℝ)..u, p t))

theorem weight_pos (p : ℝ → ℝ) (u : ℝ) : 0 < weight p u := exp_pos _

theorem hasDerivAt_weight {p : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hp : ContinuousOn p (Ioi 0)) : HasDerivAt (weight p) (-p u * weight p u) u := by
  have hel : uIcc (1 : ℝ) u ⊆ Ioi 0 := by
    intro t ht
    exact (lt_min (by norm_num) hu).trans_le ht.1
  have hc := (hp u hu).continuousAt (Ioi_mem_nhds hu)
  unfold weight
  simpa [Pi.neg_apply, mul_comm] using
    (intervalIntegral.integral_hasDerivAt_right (hp.mono hel).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hp u hu) hc).neg.exp

theorem hasDerivAt_weighted {p f : ℝ → ℝ} {u d : ℝ} (hu : 0 < u)
    (hp : ContinuousOn p (Ioi 0))
    (hf : HasDerivAt f (p u * f u + d) u) :
    HasDerivAt (fun t => weight p t * f t) (weight p u * d) u := by
  convert (hasDerivAt_weight hu hp).mul hf using 1
  ring

theorem continuousAt_logSlope (a : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (logSlope a) u := (hasDerivAt_logSlope a hu).continuousAt

noncomputable def slopeResidual (a u : ℝ) : ℝ :=
  logSlope a u ^ 2 - u ^ 2 - a ^ 2

theorem slopeResidual_pos (a : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < slopeResidual a u := by
  let p : ℝ → ℝ := fun t => 2 * logSlope a t / t
  have hp : ContinuousOn p (Ioi 0) := by
    intro t ht
    exact ((continuousAt_logSlope a ht).const_mul 2 |>.div continuousAt_id
      (ne_of_gt ht)).continuousWithinAt
  have hweighted (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => weight p s * slopeResidual a s) (weight p t * (-2 * t)) t := by
    apply hasDerivAt_weighted ht hp
    have hder := (((hasDerivAt_logSlope a ht).pow 2).sub ((hasDerivAt_id t).pow 2)).sub_const
      (a ^ 2)
    convert hder using 1
    · rfl
    · norm_num [p, slopeResidual, id]
      ring
  have hanti : StrictAntiOn (fun t => weight p t * slopeResidual a t) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun t ht => (hweighted t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hweighted t ht).deriv]
      exact mul_neg_of_pos_of_neg (weight_pos p t) (by linarith [mem_Ioi.mp ht])
  by_contra! hbad
  have hnegative {v : ℝ} (hv : u < v) : slopeResidual a v < 0 := by
    have h := (hanti hu (hu.trans hv) hv).trans_le
      (mul_nonpos_of_nonneg_of_nonpos (weight_pos p u).le hbad)
    exact neg_of_mul_neg_right h (weight_pos p v).le
  have hy : StrictAntiOn (logSlope a) (Ici u) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici u)
    · intro t ht
      exact (continuousAt_logSlope a (hu.trans_le ht)).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_logSlope a (hu.trans ht)).deriv]
      exact div_neg_of_neg_of_pos (hnegative ht) (hu.trans ht)
  let v := max u (logSlope a u) + 1
  have huv : u < v := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hyv : logSlope a u < v := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  exact (not_lt_of_ge (logSlope_ge a (hu.trans huv)))
    ((hy (mem_Ici.mpr le_rfl) (mem_Ici.mpr huv.le) huv).trans hyv)

theorem strictMonoOn_logSlope (a : ℝ) : StrictMonoOn (logSlope a) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun u hu => (continuousAt_logSlope a hu).continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_logSlope a hu).deriv]
    exact div_pos (slopeResidual_pos a hu) hu

noncomputable def cubic (a s : ℝ) : ℝ := 4 * s ^ 3 - s ^ 2 - s - 2 * a ^ 2

theorem hasDerivAt_signNumerator (a : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (signNumerator a)
      (((1 + 4 * logSlope a u) / u) * signNumerator a u + cubic a (logSlope a u) / u) u := by
  have hY := hasDerivAt_logSlope a hu
  have hd := ((((hasDerivAt_id u).pow 2).add_const (a ^ 2)).add hY).sub
    ((hY.pow 2).const_mul 2)
  convert hd using 1
  · rfl
  · unfold signNumerator cubic
    norm_num [id]
    field_simp
    ring

theorem signNumerator_eventually_pos {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < signNumerator a u := by
  rcases ha.eq_or_lt with rfl | ha
  · have hsmall := tendsto_logSlope_zero_order.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [self_mem_nhdsWithin, hsmall] with u hu hy
    have hy0 : 0 < logSlope 0 u := (mem_Ioi.mp hu).trans_le (logSlope_ge 0 hu)
    have hprod := mul_pos hy0 (show 0 < (1 : ℝ) - 2 * logSlope 0 u by
      linarith)
    unfold signNumerator
    nlinarith only [hprod, sq_nonneg u]
  · have hy := tendsto_logSlope_pos_order ha ha1
    have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := continuousAt_id.continuousWithinAt
    have hlim : Tendsto (signNumerator a) (𝓝[>] 0) (𝓝 (a * (1 - a))) := by
      have hh := (((hu.pow 2).add_const (a ^ 2)).add hy).sub ((hy.pow 2).const_mul 2)
      have hvalue : (0 : ℝ) ^ 2 + a ^ 2 + a - 2 * a ^ 2 = a * (1 - a) := by ring
      rw [hvalue] at hh
      exact hh
    exact hlim.eventually (Ioi_mem_nhds (mul_pos ha (sub_pos.mpr ha1)))

theorem signNumerator_neg_of_two_le {a u : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hu : 2 ≤ u) :
    signNumerator a u < 0 := by
  have hu0 : 0 < u := by linarith
  have hY := logSlope_ge a hu0
  have hprod := mul_nonneg (sub_nonneg.mpr hY)
    (show 0 ≤ 2 * (logSlope a u + u) - 1 by linarith)
  have hu2 := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u + 1 by linarith)
  have ha2 := mul_pos (sub_pos.mpr ha1) (show 0 < 1 + a by linarith)
  unfold signNumerator
  nlinarith

end BesselIntegral
