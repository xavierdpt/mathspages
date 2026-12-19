module

public import Mathlib

/-!
# Frictional unemployment

Jobs end at rate `s` (a fraction `s` of the employed lose their job per unit of
time) and the unemployed find a job at rate `f`. With `u` the unemployed
fraction of the labour force, the flows into and out of unemployment are
`s * (1 - u)` and `f * u`. In a steady state they are equal.
-/

@[expose] public section

namespace Homelessness

/-- The steady state is `u = s / (s + f)`. -/
theorem steady_state_unemployment {s f u : ℝ} (hsf : 0 < s + f)
    (hss : s * (1 - u) = f * u) : u = s / (s + f) := by
  rw [eq_div_iff hsf.ne']
  linear_combination -hss

/-- If jobs end at a positive rate and the job-finding rate is finite,
steady-state unemployment is positive. -/
theorem unemployment_pos {s f u : ℝ} (hs : 0 < s) (hf : 0 ≤ f)
    (hss : s * (1 - u) = f * u) : 0 < u := by
  rw [steady_state_unemployment (by linarith) hss]
  positivity

/-- ... but it can be made as small as we like by raising the job-finding rate. -/
theorem unemployment_small {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ, 0 ≤ f ∧ s / (s + f) < ε := by
  refine ⟨s / ε, by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have : s < ε * s + s := by nlinarith
  calc s < ε * s + s := this
    _ = ε * (s + s / ε) := by field_simp

end Homelessness

end
