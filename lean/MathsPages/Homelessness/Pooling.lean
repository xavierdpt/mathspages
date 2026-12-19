module

public import Mathlib

/-!
# Pooled insurance needs far fewer spare units

Each of `N` households loses its home with probability `q`, independently.
If every household insures itself with a spare unit, `N` spare units are
needed. A common reserve only has to cover the households that actually lose
their home. Their number has mean `N q` and standard deviation
`√(N q (1 - q))`, and by Chebyshev's inequality it exceeds
`N q + z √(N q (1 - q))` with probability at most `1 / z²`. So a reserve of
that size suffices, except with probability at most `1 / z²`.

We prove the algebra: this reserve is at most `N` as soon as `z² q ≤ N (1 - q)`,
and per household it tends to `q` as `N` grows.
-/

@[expose] public section

namespace Homelessness

open Real Filter Topology

/-- Size of a pooled reserve covering `z` standard deviations above the mean. -/
noncomputable def reserve (N q z : ℝ) : ℝ := N * q + z * √(N * q * (1 - q))

variable {N q z : ℝ}

theorem reserve_le (hN : 0 ≤ N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz : 0 ≤ z)
    (h : z ^ 2 * q ≤ N * (1 - q)) : reserve N q z ≤ N := by
  unfold reserve
  have key : z * √(N * q * (1 - q)) ≤ N * (1 - q) := by
    have hX : 0 ≤ N * q * (1 - q) := by have := sub_nonneg.mpr hq1; positivity
    have hY : 0 ≤ N * (1 - q) := by have := sub_nonneg.mpr hq1; positivity
    calc z * √(N * q * (1 - q)) = √(z ^ 2 * (N * q * (1 - q))) := by
          rw [sqrt_mul (sq_nonneg z) (N * q * (1 - q)), sqrt_sq hz]
      _ ≤ √((N * (1 - q)) ^ 2) := by
          apply sqrt_le_sqrt
          have : z ^ 2 * q * (N * (1 - q)) ≤ N * (1 - q) * (N * (1 - q)) :=
            mul_le_mul_of_nonneg_right h hY
          nlinarith
      _ = N * (1 - q) := sqrt_sq hY
  linarith

/-- Per household, the reserve is `q + z √(q (1 - q) / N)`. -/
theorem reserve_div (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    reserve N q z / N = q + z * √(q * (1 - q) / N) := by
  unfold reserve
  have hX : 0 ≤ q * (1 - q) := by have := sub_nonneg.mpr hq1; positivity
  have : √(N * q * (1 - q)) = N * √(q * (1 - q) / N) := by
    rw [show N * q * (1 - q) = N ^ 2 * (q * (1 - q) / N) by field_simp]
    rw [sqrt_mul (by positivity), sqrt_sq hN.le]
  rw [this]
  field_simp

/-- As the number of households grows, the reserve per household tends to
`q`, the probability of losing one's home, instead of the `1` spare unit per
household of self-insurance. -/
theorem reserve_per_household (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Tendsto (fun N => reserve N q z / N) atTop (𝓝 q) := by
  have h1 : Tendsto (fun N : ℝ => q * (1 - q) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun N : ℝ => q + z * √(q * (1 - q) / N)) atTop (𝓝 q) := by
    have := ((continuous_sqrt.tendsto 0).comp h1).const_mul z |>.const_add q
    simpa using this
  apply h2.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (reserve_div hN hq0 hq1).symm

end Homelessness

end
