import BesselRiccati

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselIntegral

theorem cubic_neg_of_le_half (a : ℝ) {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    cubic a s < 0 := by
  have h := mul_nonneg hs.le (mul_nonneg
    (show 0 ≤ 1 - 2 * s by linarith) (show 0 ≤ 1 + 2 * s by linarith))
  unfold cubic
  nlinarith [sq_pos_of_pos hs, sq_nonneg a]

theorem strictMonoOn_cubic (a : ℝ) : StrictMonoOn (cubic a) (Ici (1 / 2)) := by
  have hd (s : ℝ) : HasDerivAt (cubic a) (12 * s ^ 2 - 2 * s - 1) s := by
    have h := (((((hasDerivAt_id s).pow 3).const_mul 4).sub ((hasDerivAt_id s).pow 2)).sub
      (hasDerivAt_id s)).sub_const (2 * a ^ 2)
    convert h using 1
    · rfl
    · norm_num [id]
      ring
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun s _ => (hd s).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    have hs' : (1 / 2 : ℝ) < s := hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hs'.le)
      (show 0 ≤ 12 * s + 4 by linarith)]

theorem cubic_switch {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    ∃ r : ℝ, a < r ∧ (∀ s : ℝ, 0 < s → s < r → cubic a s < 0) ∧
      (∀ s : ℝ, r < s → 0 < cubic a s) := by
  have hhalf := cubic_neg_of_le_half a (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  have htwo : 0 < cubic a 2 := by
    have ha2 := mul_pos (sub_pos.mpr ha1) (show 0 < 1 + a by linarith)
    unfold cubic
    nlinarith
  have hc : Continuous (cubic a) := by unfold cubic; fun_prop
  have h0 : (0 : ℝ) ∈ Icc (cubic a (1 / 2)) (cubic a 2) := ⟨hhalf.le, htwo.le⟩
  obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2)
    hc.continuousOn h0
  have hm := strictMonoOn_cubic a
  have hl {s : ℝ} (hs : 0 < s) (hsr : s < r) : cubic a s < 0 := by
    by_cases hs2 : s ≤ 1 / 2
    · exact cubic_neg_of_le_half a hs hs2
    · exact (hm (mem_Ici.mpr (le_of_not_ge hs2)) (mem_Ici.mpr hr.1) hsr).trans_le hrz.le
  have hh {s : ℝ} (hrs : r < s) : 0 < cubic a s :=
    hrz.ge.trans_lt (hm (mem_Ici.mpr hr.1) (mem_Ici.mpr (hr.1.trans hrs.le)) hrs)
  have har : a < r := by
    rcases ha.eq_or_lt with rfl | ha
    · linarith [hr.1]
    · have han : cubic a a < 0 := by
        have h := mul_neg_of_pos_of_neg ha (sub_neg.mpr ha1)
        have h' := mul_neg_of_neg_of_pos h (show 0 < 4 * a + 1 by positivity)
        unfold cubic
        nlinarith only [h']
      by_contra! hra
      rcases hra.eq_or_lt with he | hlt
      · have hz : cubic a a = 0 := by simpa only [he] using hrz
        linarith
      · exact (not_lt_of_ge (hh hlt).le) han
  exact ⟨r, har, fun _ => hl, fun _ => hh⟩

theorem exists_slope_value {a r : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (har : a < r) :
    ∃ u : ℝ, 0 < u ∧ logSlope a u = r := by
  have hnear := (tendsto_logSlope_order ha ha1).eventually (Iio_mem_nhds har)
  have hsmall : ∃ u : ℝ, 0 < u ∧ logSlope a u < r := by
    have h : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ logSlope a u < r := by
      filter_upwards [self_mem_nhdsWithin, hnear] with u hu hy
      exact ⟨hu, hy⟩
    exact h.exists
  obtain ⟨u, hu, huy⟩ := hsmall
  let v := max u r + 1
  have huv : u < v := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hrv : r < logSlope a v :=
    (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one).trans_le (logSlope_ge a (hu.trans huv))
  have hc : ContinuousOn (logSlope a) (Icc u v) := fun t ht =>
    (continuousAt_logSlope a (hu.trans_le ht.1)).continuousWithinAt
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc huv.le hc
    (show r ∈ Icc (logSlope a u) (logSlope a v) from ⟨huy.le, hrv.le⟩)
  exact ⟨x, hu.trans_le hx.1, hxy⟩

theorem signNumerator_switch {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    ∃ c : ℝ, 0 < c ∧ (∀ u : ℝ, 0 < u → u < c → 0 < signNumerator a u) ∧
      (∀ u : ℝ, c < u → signNumerator a u < 0) := by
  obtain ⟨r, har, hHneg, hHpos⟩ := cubic_switch ha ha1
  obtain ⟨b, hb, hyb⟩ := exists_slope_value ha ha1 har
  let p : ℝ → ℝ := fun t => (1 + 4 * logSlope a t) / t
  let J : ℝ → ℝ := fun t => weight p t * signNumerator a t
  have hp : ContinuousOn p (Ioi 0) := fun t ht =>
    (continuousAt_const.add ((continuousAt_logSlope a ht).const_mul 4) |>.div
      continuousAt_id (ne_of_gt ht)).continuousWithinAt
  have hj (t : ℝ) (ht : 0 < t) :
      HasDerivAt J (weight p t * (cubic a (logSlope a t) / t)) t :=
    hasDerivAt_weighted ht hp (hasDerivAt_signNumerator a ht)
  have hanti : StrictAntiOn J (Ioc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 b)
    · exact fun t ht => (hj t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hj t ht.1).deriv]
      have hy := (strictMonoOn_logSlope a ht.1 hb ht.2).trans_eq hyb
      exact mul_neg_of_pos_of_neg (weight_pos p t)
        (div_neg_of_neg_of_pos (hHneg _ (ht.1.trans_le (logSlope_ge a ht.1)) hy) ht.1)
  have hmono : StrictMonoOn J (Ici b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici b)
    · exact fun t ht => (hj t (hb.trans_le ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := hb.trans ht
      rw [(hj t ht0).deriv]
      have hy := hyb.ge.trans_lt (strictMonoOn_logSlope a hb ht0 ht)
      exact mul_pos (weight_pos p t) (div_pos (hHpos _ hy) ht0)
  have htail (t : ℝ) (ht : b ≤ t) : J t < 0 := by
    let v := max t 2 + 1
    have htv : t < v := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
    have hv2 : (2 : ℝ) ≤ v := (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one).le
    have hJ := mul_neg_of_pos_of_neg (weight_pos p v) (signNumerator_neg_of_two_le ha ha1 hv2)
    exact (hmono (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans htv.le)) htv).trans hJ
  have hnear : ∃ u : ℝ, u ∈ Ioo 0 b ∧ 0 < signNumerator a u := by
    have hinterval : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
    exact (hinterval.and (signNumerator_eventually_pos ha ha1)).exists
  obtain ⟨u, hu, hGu⟩ := hnear
  have hJu : 0 < J u := mul_pos (weight_pos p u) hGu
  have hJb := htail b le_rfl
  have hc : ContinuousOn J (Icc u b) :=
    fun t ht => (hj t (hu.1.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc', hJc⟩ := intermediate_value_Icc' hu.2.le hc
    (show (0 : ℝ) ∈ Icc (J b) (J u) from ⟨hJb.le, hJu.le⟩)
  have hc0 : 0 < c := hu.1.trans_le hc'.1
  refine ⟨c, hc0, ?_, ?_⟩
  · intro t ht htc
    have h := hJc.ge.trans_lt (hanti (show t ∈ Ioc 0 b from ⟨ht, htc.le.trans hc'.2⟩)
      (show c ∈ Ioc 0 b from ⟨hc0, hc'.2⟩) htc)
    exact pos_of_mul_pos_right h (weight_pos p t).le
  · intro t hct
    have h : J t < 0 := by
      by_cases htb : t ≤ b
      · exact (hanti (show c ∈ Ioc 0 b from ⟨hc0, hc'.2⟩)
          (show t ∈ Ioc 0 b from ⟨hc0.trans hct, htb⟩) hct).trans_le hJc.le
      · exact htail t (le_of_not_ge htb)
    exact neg_of_mul_neg_right h (weight_pos p t).le

theorem unique_turning_point {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    ∃! c : ℝ, 0 < c ∧ StrictMonoOn (ratio a) (Ioc 0 c) ∧ StrictAntiOn (ratio a) (Ici c) := by
  obtain ⟨c, hc, hpos, hneg⟩ := signNumerator_switch ha ha1
  have hM : StrictMonoOn (ratio a) (Ioc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 c)
    · exact fun u hu => (hasDerivAt_ratio a hu.1).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioc] at hu
      rw [(hasDerivAt_ratio a hu.1).deriv]
      exact div_pos (hpos _ hu.1 hu.2) (mul_pos (pow_pos hu.1 _) (moment_zero_pos a hu.1))
  have hA : StrictAntiOn (ratio a) (Ici c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici c)
    · exact fun u hu => (hasDerivAt_ratio a (hc.trans_le hu)).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu0 : 0 < u := hc.trans hu
      rw [(hasDerivAt_ratio a hu0).deriv]
      exact div_neg_of_neg_of_pos (hneg _ hu) (mul_pos (pow_pos hu0 _) (moment_zero_pos a hu0))
  refine ⟨c, ⟨hc, hM, hA⟩, ?_⟩
  rintro d ⟨hd, hdM, hdA⟩
  rcases lt_trichotomy d c with h | h | h
  · have h₁ := hM (show d ∈ Ioc 0 c from ⟨hd, h.le⟩)
      (show c ∈ Ioc 0 c from ⟨hc, le_rfl⟩) h
    have h₂ := hdA (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
    exact False.elim (lt_asymm h₁ h₂)
  · exact h
  · have h₁ := hdM (show c ∈ Ioc 0 d from ⟨hc, h.le⟩)
      (show d ∈ Ioc 0 d from ⟨hd, le_rfl⟩) h
    have h₂ := hA (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
    exact False.elim (lt_asymm h₁ h₂)

end BesselIntegral
