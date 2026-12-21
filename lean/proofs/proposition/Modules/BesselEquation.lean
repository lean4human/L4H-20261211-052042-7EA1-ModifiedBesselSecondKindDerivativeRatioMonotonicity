import BesselIntegral

open Real MeasureTheory Set Filter
open scoped Topology

namespace BesselIntegral

theorem moment_zero_pos (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < moment 0 ν u := by
  have hpos (t : ℝ) : 0 < kernel 0 ν u t := by
    simpa [kernel] using mul_pos (exp_pos (-u * cosh t)) (cosh_pos (ν * t))
  rw [moment, integral_pos_iff_support_of_nonneg (fun t => (hpos t).le)
    (integrable_kernel 0 ν hu)]
  have hs : Function.support (kernel 0 ν u) = Set.univ := by
    ext t
    simp [(hpos t).ne']
  rw [hs, Measure.restrict_apply_univ]
  have hinterval : volume (Ioo (0 : ℝ) 1) ≤ volume (Ioi (0 : ℝ)) :=
    measure_mono (fun _ ht => ht.1)
  exact lt_of_lt_of_le (by simp) hinterval

theorem moment_one_le_neg_zero (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    moment 1 ν u ≤ -moment 0 ν u := by
  rw [moment, moment, ← integral_neg]
  apply integral_mono (integrable_kernel 1 ν hu) (integrable_kernel 0 ν hu).neg
  intro t
  simp only [Pi.neg_apply, kernel, pow_one, pow_zero, one_mul, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (exp_pos _).le (one_le_cosh t)) (cosh_pos _).le)

theorem abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  rw [abs_le, sinh_eq, cosh_eq]
  constructor <;> linarith [exp_pos x, exp_pos (-x)]

theorem tendsto_majorant_zero (k : ℕ) (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (majorant k ν u) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ => (u / 8) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity : 0 < u / 8)
  have ht : Tendsto (fun t : ℝ => (u / 8) * t ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hlin
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h0 : 0 ≤ t := by linarith
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) h0])
      (by positivity)
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul
    (exp (2 * ((k : ℝ) + |ν|) ^ 2 / u))
  unfold majorant
  simpa [Function.comp_def, ← neg_mul] using he

noncomputable def wronskian (ν u t : ℝ) : ℝ :=
  (-u * sinh t) * exp (-u * cosh t) * cosh (ν * t) -
    exp (-u * cosh t) * (ν * sinh (ν * t))

theorem hasDerivAt_wronskian (ν u t : ℝ) :
    HasDerivAt (wronskian ν u)
      (u ^ 2 * kernel 2 ν u t + u * kernel 1 ν u t -
        (u ^ 2 + ν ^ 2) * kernel 0 ν u t) t := by
  have hf : HasDerivAt (fun s => exp (-u * cosh s))
      ((-u * sinh t) * exp (-u * cosh t)) t := by
    convert ((hasDerivAt_cosh t).const_mul (-u)).exp using 1
    ring
  have hg : HasDerivAt (fun s => cosh (ν * s)) (ν * sinh (ν * t)) t := by
    convert (hasDerivAt_cosh (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)
      using 1 <;> simp [Function.comp_def, mul_comm]
  have hg' : HasDerivAt (fun s => ν * sinh (ν * s)) (ν * (cosh (ν * t) * ν)) t := by
    simpa [Function.comp_def] using
      ((hasDerivAt_sinh (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)).const_mul ν
  convert ((((hasDerivAt_sinh t).const_mul (-u)).mul hf).mul hg).sub (hf.mul hg')
    using 1
  · rfl
  · simp only [kernel, pow_zero, pow_one, one_mul, Pi.mul_apply]
    linear_combination (u ^ 2 * exp (-u * cosh t) * cosh (ν * t)) *
      (cosh_sq_sub_sinh_sq t)

theorem tendsto_wronskian_zero (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (wronskian ν u) atTop (𝓝 0) := by
  have hbound : ∀ t, 0 ≤ t → ‖wronskian ν u t‖ ≤
      u * majorant 1 ν u t + |ν| * majorant 0 ν u t := by
    intro t ht
    have hA : ‖(-u * sinh t) * exp (-u * cosh t) * cosh (ν * t)‖ ≤
        u * ‖kernel 1 ν u t‖ := by
      simp only [kernel, Real.norm_eq_abs, abs_mul, abs_neg, pow_one,
        abs_of_pos hu, abs_of_pos (exp_pos _), abs_of_pos (cosh_pos _)]
      calc
        _ ≤ (u * cosh t * exp (-u * cosh t)) * cosh (ν * t) := by
          gcongr
          exact abs_sinh_le_cosh t
        _ = _ := by ring
    have hB : ‖exp (-u * cosh t) * (ν * sinh (ν * t))‖ ≤
        |ν| * ‖kernel 0 ν u t‖ := by
      simp only [kernel, Real.norm_eq_abs, abs_mul, pow_zero, one_mul,
        abs_of_pos (exp_pos _), abs_of_pos (cosh_pos _)]
      calc
        _ ≤ exp (-u * cosh t) * (|ν| * cosh (ν * t)) := by
          gcongr
          exact abs_sinh_le_cosh (ν * t)
        _ = _ := by ring
    unfold wronskian
    refine (norm_sub_le _ _).trans ((add_le_add hA hB).trans ?_)
    gcongr
    · exact norm_kernel_le_majorant 1 ν hu le_rfl ht
    · exact norm_kernel_le_majorant 0 ν hu le_rfl ht
  have htop : Tendsto (fun t => u * majorant 1 ν u t + |ν| * majorant 0 ν u t)
      atTop (𝓝 0) := by
    simpa using ((tendsto_majorant_zero 1 ν hu).const_mul u).add
      ((tendsto_majorant_zero 0 ν hu).const_mul |ν|)
  refine squeeze_zero_norm' ?_ htop
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hbound t ht

theorem bessel_moment_equation (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    u ^ 2 * moment 2 ν u + u * moment 1 ν u = (u ^ 2 + ν ^ 2) * moment 0 ν u := by
  let d : ℝ → ℝ := fun t =>
    u ^ 2 * kernel 2 ν u t + u * kernel 1 ν u t - (u ^ 2 + ν ^ 2) * kernel 0 ν u t
  have hd (t : ℝ) : HasDerivAt (wronskian ν u) (d t) t := by
    exact hasDerivAt_wronskian ν u t
  have h2 := (integrable_kernel 2 ν hu).const_mul (u ^ 2)
  have h1 := (integrable_kernel 1 ν hu).const_mul u
  have h0 := (integrable_kernel 0 ν hu).const_mul (u ^ 2 + ν ^ 2)
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun t _ => hd t) ((h2.add h1).sub h0) (tendsto_wronskian_zero ν hu)
  have hsplit := integral_sub (h2.add h1) h0
  simp only [Pi.add_apply] at hsplit
  rw [integral_add h2 h1, integral_const_mul, integral_const_mul, integral_const_mul] at hsplit
  change (∫ t in Ioi (0 : ℝ), d t) =
    u ^ 2 * moment 2 ν u + u * moment 1 ν u - (u ^ 2 + ν ^ 2) * moment 0 ν u at hsplit
  simp only [wronskian, sinh_zero, mul_zero, zero_mul, sub_zero] at hi
  exact sub_eq_zero.mp (hsplit.symm.trans hi)

end BesselIntegral
