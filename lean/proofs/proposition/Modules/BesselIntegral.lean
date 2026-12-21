import Mathlib

open Real MeasureTheory Set Filter

namespace BesselIntegral

noncomputable def kernel (k : ℕ) (ν u t : ℝ) : ℝ :=
  (-cosh t) ^ k * exp (-u * cosh t) * cosh (ν * t)

noncomputable def moment (k : ℕ) (ν u : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), kernel k ν u t

theorem continuous_kernel (k : ℕ) (ν u : ℝ) : Continuous (kernel k ν u) := by
  unfold kernel
  fun_prop

theorem hasDerivAt_kernel (k : ℕ) (ν u t : ℝ) :
    HasDerivAt (fun u => kernel k ν u t) (kernel (k + 1) ν u t) u := by
  have hlin : HasDerivAt (fun v : ℝ => -v * cosh t) (-cosh t) u := by
    simpa using (hasDerivAt_id u).neg.mul_const (cosh t)
  convert (hlin.exp.const_mul ((-cosh t) ^ k)).mul_const (cosh (ν * t)) using 1
  · rfl
  · unfold kernel
    rw [pow_succ]
    ring

theorem cosh_le_exp_abs (t : ℝ) : cosh t ≤ exp |t| := by
  rw [cosh_eq]
  linarith [exp_le_exp.mpr (le_abs_self t), exp_le_exp.mpr (neg_le_abs t)]

theorem cosh_ge_sq_quarter {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 4 ≤ cosh t := by
  rw [cosh_eq]
  linarith [quadratic_le_exp_of_nonneg ht, (exp_pos (-t)).le]

noncomputable def majorant (k : ℕ) (ν a t : ℝ) : ℝ :=
  exp (2 * ((k : ℝ) + |ν|) ^ 2 / a) * exp (-(a / 8) * t ^ 2)

theorem integrable_majorant (k : ℕ) (ν : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (majorant k ν a) := by
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < a / 8)).const_mul _

theorem norm_kernel_le_majorant (k : ℕ) (ν : ℝ) {a u t : ℝ}
    (ha : 0 < a) (hu : a ≤ u) (ht : 0 ≤ t) :
    ‖kernel k ν u t‖ ≤ majorant k ν a t := by
  let m : ℝ := (k : ℝ) + |ν|
  have hcosh : cosh t ^ k ≤ exp ((k : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (cosh_pos _).le (by simpa [abs_of_nonneg ht] using cosh_le_exp_abs t) k
  have hν : cosh (ν * t) ≤ exp (|ν| * t) := by
    simpa only [abs_mul, abs_of_nonneg ht] using cosh_le_exp_abs (ν * t)
  have hu' : -u * cosh t ≤ -(a * t ^ 2 / 4) := by
    have h₁ := mul_le_mul_of_nonneg_right hu (cosh_pos t).le
    have h₂ := mul_le_mul_of_nonneg_left (cosh_ge_sq_quarter ht) ha.le
    linarith
  have hsq : -(a * t ^ 2 / 4) + m * t ≤ 2 * m ^ 2 / a - (a / 8) * t ^ 2 := by
    apply (le_of_mul_le_mul_right ?_ ha)
    field_simp
    nlinarith only [sq_nonneg (a * t - 4 * m)]
  rw [kernel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_of_pos (cosh_pos t), abs_of_pos (exp_pos _), abs_of_pos (cosh_pos _)]
  calc
    _ ≤ exp ((k : ℝ) * t) * exp (-(a * t ^ 2 / 4)) * exp (|ν| * t) := by
      gcongr
    _ = exp (-(a * t ^ 2 / 4) + m * t) := by
      rw [← exp_add, ← exp_add]
      congr 1
      dsimp [m]
      ring
    _ ≤ majorant k ν a t := by
      unfold majorant
      rw [← exp_add]
      exact exp_le_exp.mpr (by dsimp [m] at hsq; linarith)

theorem integrable_kernel (k : ℕ) (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (kernel k ν u) (Ioi 0) := by
  apply ((integrable_majorant k ν hu).integrableOn (s := Ioi (0 : ℝ))).mono'
    (continuous_kernel k ν u).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact norm_kernel_le_majorant k ν hu le_rfl (mem_Ioi.mp ht).le

theorem hasDerivAt_moment (k : ℕ) (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (moment k ν) (moment (k + 1) ν u) u := by
  let a := u / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hau : a < u := by dsimp [a]; linarith
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := kernel k ν) (F' := kernel (k + 1) ν)
    (bound := majorant (k + 1) ν a) (s := Ioi a) (Ioi_mem_nhds hau)
    (Eventually.of_forall fun v => (continuous_kernel k ν v).aestronglyMeasurable)
    (integrable_kernel k ν hu)
    (continuous_kernel (k + 1) ν u).aestronglyMeasurable ?_
    (integrable_majorant (k + 1) ν ha).integrableOn
    (Eventually.of_forall fun t v _ => hasDerivAt_kernel k ν v t)).2
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact fun v hv => norm_kernel_le_majorant (k + 1) ν ha (mem_Ioi.mp hv).le (mem_Ioi.mp ht).le

end BesselIntegral
