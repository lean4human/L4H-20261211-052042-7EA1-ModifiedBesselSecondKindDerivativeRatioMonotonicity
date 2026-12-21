import BesselEquation

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselIntegral

noncomputable def logSlope (ν u : ℝ) : ℝ := -u * moment 1 ν u / moment 0 ν u

noncomputable def ratio (ν u : ℝ) : ℝ := deriv (moment 0 ν) u / moment 0 ν u ^ 2

noncomputable def signNumerator (ν u : ℝ) : ℝ :=
  u ^ 2 + ν ^ 2 + logSlope ν u - 2 * logSlope ν u ^ 2

theorem logSlope_ge (ν : ℝ) {u : ℝ} (hu : 0 < u) : u ≤ logSlope ν u := by
  rw [logSlope, le_div_iff₀ (moment_zero_pos ν hu)]
  nlinarith [mul_le_mul_of_nonneg_left (moment_one_le_neg_zero ν hu) hu.le]

theorem hasDerivAt_logSlope (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (logSlope ν) ((logSlope ν u ^ 2 - u ^ 2 - ν ^ 2) / u) u := by
  have hpos := moment_zero_pos ν hu
  have heq := bessel_moment_equation ν hu
  have hd := ((hasDerivAt_id u).neg.mul (hasDerivAt_moment 1 ν hu)).div
    (hasDerivAt_moment 0 ν hu) hpos.ne'
  convert hd using 1
  · rfl
  · unfold logSlope
    norm_num [Pi.mul_apply, Pi.neg_apply, id]
    field_simp
    linear_combination moment 0 ν u * heq

theorem hasDerivAt_ratio (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (ratio ν) (signNumerator ν u / (u ^ 2 * moment 0 ν u)) u := by
  have hpos := moment_zero_pos ν hu
  have heq := bessel_moment_equation ν hu
  have hd := (hasDerivAt_moment 1 ν hu).div
    ((hasDerivAt_moment 0 ν hu).pow 2) (pow_ne_zero 2 hpos.ne')
  convert hd.congr_of_eventuallyEq ?_ using 1
  · unfold signNumerator logSlope
    norm_num [Pi.pow_apply]
    field_simp
    linear_combination -moment 0 ν u * heq
  · filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [ratio, (hasDerivAt_moment 0 ν (mem_Ioi.mp hx)).deriv, Pi.div_apply, Pi.pow_apply]

theorem moment_zero_even (ν u : ℝ) : moment 0 (-ν) u = moment 0 ν u := by
  simp only [moment, kernel, pow_zero, one_mul, neg_mul, cosh_neg]

theorem logSlope_recurrence (a : ℝ) {u : ℝ} (hu : 0 < u) :
    logSlope a u = a + u * moment 0 (a - 1) u / moment 0 a u := by
  let boundary : ℝ → ℝ := fun t => exp (-u * cosh t) * sinh (a * t)
  let d : ℝ → ℝ := fun t =>
    a * kernel 0 a u t + u * kernel 1 a u t + u * kernel 0 (a - 1) u t
  have hd (t : ℝ) : HasDerivAt boundary (d t) t := by
    have hf : HasDerivAt (fun s => exp (-u * cosh s))
        ((-u * sinh t) * exp (-u * cosh t)) t := by
      convert ((hasDerivAt_cosh t).const_mul (-u)).exp using 1
      ring
    have hg : HasDerivAt (fun s => sinh (a * s)) (cosh (a * t) * a) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_sinh (a * t)).comp t ((hasDerivAt_id t).const_mul a)
    convert hf.mul hg using 1
    simp [d, kernel, sub_mul, cosh_sub]
    ring
  have htop : Tendsto boundary atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_majorant_zero 0 a hu)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc
      ‖boundary t‖ ≤ ‖kernel 0 a u t‖ := by
        simp only [boundary, kernel, pow_zero, one_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (cosh_pos _)]
        gcongr
        exact abs_sinh_le_cosh (a * t)
      _ ≤ majorant 0 a u t := norm_kernel_le_majorant 0 a hu le_rfl ht
  have ha := (integrable_kernel 0 a hu).const_mul a
  have h1 := (integrable_kernel 1 a hu).const_mul u
  have hb := (integrable_kernel 0 (a - 1) hu).const_mul u
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun t _ => hd t) ((ha.add h1).add hb) htop
  have hsplit := integral_add (ha.add h1) hb
  simp only [Pi.add_apply] at hsplit
  rw [integral_add ha h1, integral_const_mul, integral_const_mul, integral_const_mul] at hsplit
  change (∫ t in Ioi (0 : ℝ), d t) =
    a * moment 0 a u + u * moment 1 a u + u * moment 0 (a - 1) u at hsplit
  simp only [boundary, mul_zero, sinh_zero, sub_zero] at hi
  have h := hsplit.symm.trans hi
  unfold logSlope
  field_simp [(moment_zero_pos a hu).ne']
  linarith

end BesselIntegral
