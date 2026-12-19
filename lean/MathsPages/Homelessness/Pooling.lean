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

/-! ## Correlated risks

Households are grouped in `J` regions of `n` households each, so `N = n J`. Two
households of the same region have correlation `ω`: a flood or an earthquake hits them
together. Households of different regions are independent. The count then has mean
`N q` and variance `N q (1 - q) (1 + (n - 1) ω)`, and a reserve of `z` standard
deviations above the mean is, per household,
`q + z √(q (1 - q) (1 + (n - 1) ω) / (n J))`. -/

/-- Reserve per household, with `J` regions of `n` households and correlation `ω` inside
a region. -/
noncomputable def reservePerHousehold (q z ω n J : ℝ) : ℝ :=
  q + z * √(q * (1 - q) * (1 + (n - 1) * ω) / (n * J))

/-- With independent households (`ω = 0`), it is `reserve N q z / N` for `N = n J`. -/
theorem reservePerHousehold_indep {n J : ℝ} (hN : 0 < n * J) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    reservePerHousehold q z 0 n J = reserve (n * J) q z / (n * J) := by
  rw [reserve_div hN hq0 hq1]
  simp [reservePerHousehold]

/-- **Many regions.** With more and more regions of the same size, the reserve per
household tends to `q`. -/
theorem reserve_many_regions {ω n : ℝ} :
    Tendsto (fun J => reservePerHousehold q z ω n J) atTop (𝓝 q) := by
  have h1 : Tendsto (fun J : ℝ => q * (1 - q) * (1 + (n - 1) * ω) / n / J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 := ((continuous_sqrt.tendsto 0).comp h1).const_mul z |>.const_add q
  simp only [sqrt_zero, mul_zero, add_zero] at h2
  refine h2.congr fun J => ?_
  simp [reservePerHousehold, div_div, Function.comp]

/-- **Larger regions.** With a fixed number `J` of regions that grow, the reserve per
household tends to `q + z √(q (1 - q) ω / J)`, not to `q`. -/
theorem reserve_large_regions {ω J : ℝ} :
    Tendsto (fun n => reservePerHousehold q z ω n J) atTop
      (𝓝 (q + z * √(q * (1 - q) * ω / J))) := by
  have h1 : Tendsto (fun n : ℝ => q * (1 - q) * ((1 - ω) / n + ω) / J) atTop
      (𝓝 (q * (1 - q) * ω / J)) := by
    have : Tendsto (fun n : ℝ => (1 - ω) / n + ω) atTop (𝓝 (0 + ω)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at this
    exact (this.const_mul (q * (1 - q))).div_const J
  have h2 := ((continuous_sqrt.tendsto _).comp h1).const_mul z |>.const_add q
  apply h2.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp, reservePerHousehold]
  congr 3
  field_simp
  ring

/-- That limit is above `q` as soon as there is some correlation and some risk. -/
theorem large_regions_limit_gt {ω J : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hz : 0 < z) (hω : 0 < ω)
    (hJ : 0 < J) : q < q + z * √(q * (1 - q) * ω / J) := by
  have : 0 < √(q * (1 - q) * ω / J) := sqrt_pos.mpr (by have := sub_pos.mpr hq1; positivity)
  nlinarith

end Homelessness

end
