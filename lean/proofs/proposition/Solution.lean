import Target
import BesselSwitch

open Real MeasureTheory Set

theorem wishpool_solution : wishpool_target_prop := by
  intro ν hν
  change ∃! c : ℝ, 0 < c ∧
    StrictMonoOn (fun u => deriv (fun v => ∫ t in Ioi (0 : ℝ),
      exp (-v * cosh t) * cosh (ν * t)) u /
        (∫ t in Ioi (0 : ℝ), exp (-u * cosh t) * cosh (ν * t)) ^ 2) (Ioc 0 c) ∧
    StrictAntiOn (fun u => deriv (fun v => ∫ t in Ioi (0 : ℝ),
      exp (-v * cosh t) * cosh (ν * t)) u /
        (∫ t in Ioi (0 : ℝ), exp (-u * cosh t) * cosh (ν * t)) ^ 2) (Ici c)
  have hK : BesselIntegral.moment 0 ν = fun u =>
      ∫ t in Ioi (0 : ℝ), exp (-u * cosh t) * cosh (ν * t) := by
    funext u
    simp [BesselIntegral.moment, BesselIntegral.kernel]
  have hEq : BesselIntegral.moment 0 |ν| = BesselIntegral.moment 0 ν := by
    by_cases h : 0 ≤ ν
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      funext u
      exact BesselIntegral.moment_zero_even ν u
  have hRatio : BesselIntegral.ratio |ν| = BesselIntegral.ratio ν := by
    unfold BesselIntegral.ratio
    rw [hEq]
  have hproof := BesselIntegral.unique_turning_point (abs_nonneg ν) hν
  rw [hRatio] at hproof
  unfold BesselIntegral.ratio at hproof
  rw [hK] at hproof
  exact hproof
