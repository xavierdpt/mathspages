module

public import Mathlib

/-!
# Inflow, rehousing and deaths on the street

People lose their housing at a rate `b` (people per unit of time). Each person
on the street is rehoused at rate `r` and dies at rate `p`. With `m` the number
of people on the street, a steady state balances inflow and outflow:
`b = (r + p) * m`. Deaths per unit of time are then `D = p * m`.
-/

@[expose] public section

namespace Homelessness

/-- Steady-state deaths per unit of time: `D = p * b / (r + p)`. -/
noncomputable def deaths (b r p : ℝ) : ℝ := p * b / (r + p)

theorem deaths_of_steady {b r p m : ℝ} (hrp : 0 < r + p) (hss : b = (r + p) * m) :
    p * m = deaths b r p := by
  unfold deaths
  rw [hss]
  field_simp

/-- Deaths are positive exactly when people lose their housing (`b > 0`) and
the street kills (`p > 0`). -/
theorem deaths_pos_iff {b r p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (hrp : 0 < r + p) :
    0 < deaths b r p ↔ 0 < b ∧ 0 < p := by
  unfold deaths
  rw [div_pos_iff_of_pos_right hrp]
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne hb ?_, lt_of_le_of_ne hp ?_⟩ <;> rintro rfl <;> simp at h
  · rintro ⟨hb', hp'⟩
    positivity

/-- Rehousing faster always lowers deaths. -/
theorem deaths_antitone_r {b r r' p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hrp : 0 < r + p) (hrr : r ≤ r') :
    deaths b r' p ≤ deaths b r p := by
  unfold deaths
  exact div_le_div_of_nonneg_left (by positivity) hrp (by linarith)

/-- With `b > 0` and `p > 0` deaths never vanish, but rehousing fast enough
makes them as small as we like. -/
theorem deaths_small {b p : ℝ} (hb : 0 ≤ b) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 ≤ r ∧ deaths b r p < ε := by
  refine ⟨p * b / ε, by positivity, ?_⟩
  unfold deaths
  rw [div_lt_iff₀ (by positivity)]
  have : p * b ≤ ε * (p * b / ε) := by field_simp; rfl
  nlinarith

end Homelessness

end
