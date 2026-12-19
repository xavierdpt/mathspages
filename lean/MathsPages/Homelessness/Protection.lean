module

public import MathsPages.Homelessness.Flows

/-!
# Protecting tenants cuts both ways

Slower evictions (a smaller `e`) lower the rate `b = lossRate sA f σ e` at which housed
households lose their home. But they raise the owner's loss on a default, and owners
may then refuse the people who leave the street by finding a job, which closes that way
out. In a market without public rehousing, people leave the street at rate `fS` if
owners accept them once they have a job, and at rate `0` otherwise.
-/

@[expose] public section

namespace Homelessness

variable {sA f σ fS p : ℝ}

/-- As long as owners keep accepting applicants who found a job, slowing evictions lowers
the share in the street. -/
theorem protection_helps (hsA : 0 ≤ sA) (hc : 0 < sA + f + σ) (hσ : 0 ≤ σ)
    (hf : 0 ≤ f) (hfS : 0 ≤ fS) (hp : 0 < p) {e e' : ℝ} (he : 0 ≤ e) (hee : e ≤ e') :
    streetShare (lossRate sA f σ e) fS p ≤ streetShare (lossRate sA f σ e') fS p :=
  streetShare_mono_b (by linarith) (lossRate_nonneg hsA hf hσ he) (lossRate_mono_e hsA hc he hee)

/-- If owners accept applicants who found a job when the loss rate is `b₁` (fast evictions)
but not when it is `b₂` (slow evictions), slowing evictions raises the share in the
street if and only if `(b₁ - b₂) p < b₂ fS`. -/
theorem protection_backfires_iff {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hfS : 0 ≤ fS)
    (hp : 0 < p) :
    streetShare b₁ fS p < streetShare b₂ 0 p ↔ (b₁ - b₂) * p < b₂ * fS := by
  unfold streetShare
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The example of the page, with time in years. A fiftieth of paying households fall into
arrears each year (`sA = 1/50`), a job takes about a year to find (`f = 49/50`, `fS = 1`),
and a tenth of the people in the street die each year (`p = 1/10`). Slowing evictions from
a year (`e = 1`) to four years (`e = 1/4`) lowers the loss rate from `1/100` to `1/250`,
but if owners then refuse applicants from the street, the share in the street rises from
`1/111` to `1/26`. -/
theorem protection_example :
    lossRate (1 / 50) (49 / 50) 0 1 = 1 / 100 ∧ lossRate (1 / 50) (49 / 50) 0 (1 / 4) = 1 / 250 ∧
      streetShare (1 / 100) 1 (1 / 10) = 1 / 111 ∧ streetShare (1 / 250) 0 (1 / 10) = 1 / 26 := by
  unfold lossRate arrearsShare streetShare
  norm_num

end Homelessness

end
