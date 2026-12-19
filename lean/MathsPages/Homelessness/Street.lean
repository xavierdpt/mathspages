module

public import MathsPages.Homelessness.Flows

/-!
# Deaths in the street

Households lose their home at rate `b`; people in the street are rehoused at rate `r`
and die at rate `p`. When the flows balance, a share `streetShare b r p` of households
is in the street, and deaths per household and per unit of time are `p` times that
share.
-/

@[expose] public section

namespace Homelessness

/-- Deaths in the street, per household and per unit of time. -/
noncomputable def deaths (b r p : ℝ) : ℝ := p * streetShare b r p

variable {b r p : ℝ}

/-- Deaths are positive exactly when people lose their home (`b > 0`) and the street
kills (`p > 0`). -/
theorem deaths_pos_iff (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : 0 ≤ p) (hrp : 0 < r + p) :
    0 < deaths b r p ↔ 0 < b ∧ 0 < p := by
  unfold deaths
  constructor
  · intro h
    have hm := streetShare_nonneg hb hr hp
    refine ⟨(streetShare_pos_iff hb hrp).mp ?_, ?_⟩
    · rcases eq_or_lt_of_le hm with h0 | h0
      · rw [← h0] at h; simp at h
      · exact h0
    · rcases eq_or_lt_of_le hp with h0 | h0
      · rw [← h0] at h; simp at h
      · exact h0
  · rintro ⟨hb', hp'⟩
    exact mul_pos hp' ((streetShare_pos_iff hb hrp).mpr hb')

/-- Rehousing faster always lowers deaths. -/
theorem deaths_antitone_r (hb : 0 ≤ b) (hp : 0 ≤ p) (hrp : 0 < r + p) {r' : ℝ} (hrr : r ≤ r') :
    deaths b r' p ≤ deaths b r p :=
  mul_le_mul_of_nonneg_left (streetShare_anti_r hb hrp hrr) hp

/-- Rehousing fast enough makes deaths as small as we like. -/
theorem deaths_small (hb : 0 ≤ b) (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 ≤ r ∧ deaths b r p < ε := by
  obtain ⟨r, hr, h⟩ := streetShare_small hb hp (show 0 < ε / (p + 1) by positivity)
  refine ⟨r, hr, ?_⟩
  unfold deaths
  calc p * streetShare b r p ≤ p * (ε / (p + 1)) := mul_le_mul_of_nonneg_left h.le hp
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

/-- **Care raises the count.** Lowering the death rate from `p'` to `p` leaves more people
in the street. -/
theorem care_raises_count (hb : 0 ≤ b) (hrp : 0 < r + p) {p' : ℝ} (hpp : p ≤ p') :
    streetShare b r p' ≤ streetShare b r p :=
  streetShare_anti_p hb hrp hpp

/-- **Care lowers deaths.** Lowering the death rate from `p'` to `p` lowers deaths. -/
theorem care_lowers_deaths (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : 0 ≤ p) {p' : ℝ} (hpp : p ≤ p') :
    deaths b r p ≤ deaths b r p' := by
  unfold deaths streetShare
  rcases eq_or_lt_of_le (show 0 ≤ b + r by positivity) with h | h
  · have hb0 : b = 0 := by linarith
    subst hb0
    simp
  · rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hb h.le) (sub_nonneg.mpr hpp)]

end Homelessness

end
