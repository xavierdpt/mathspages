module

public import Mathlib

/-!
# The flows of the model

Housed households either pay their rent or are in arrears. A paying household
falls into arrears at rate `sA` (it lost its job and its income without a job
does not cover subsistence and rent) and gets out of arrears at rate `f` (it
finds a job). Households in arrears are evicted at rate `e`. Every housed
household also loses its home at rate `σ` for other reasons: illness, violence,
a separation, a fire. People in the street are rehoused at rate `r` and die at
rate `p`; a household that dies is replaced by a new one. A household that
leaves the street, in either way, starts again as paying.

With `P`, `A` and `m` the fractions of households that pay, are in arrears, and
are in the street, a steady state balances the flows into and out of each
state. We solve it, and prove how its solution depends on each rate.

We also treat three variants: some people rehoused straight into arrears
(recurrence), a second, chronic, stage in the street, and offers of housing
that may be refused.
-/

@[expose] public section

namespace Homelessness

/-- Share of housed households that are in arrears: `u = sA / (sA + f + σ + e)`. -/
noncomputable def arrearsShare (sA f σ e : ℝ) : ℝ := sA / (sA + f + σ + e)

/-- Rate at which a housed household loses its home: `b = σ + e u`. -/
noncomputable def lossRate (sA f σ e : ℝ) : ℝ := σ + e * arrearsShare sA f σ e

/-- Fraction of households in the street when the flows balance: `b / (b + r + p)`. -/
noncomputable def streetShare (b r p : ℝ) : ℝ := b / (b + r + p)

/-! ## Solving the steady state -/

section SteadyState

variable {sA f σ e r p P A m : ℝ}

/-- The balance equations have exactly one solution: the share in arrears among the
housed is `arrearsShare`, and the share in the street is `streetShare (lossRate ..) r p`. -/
theorem steady_state (hsA : 0 ≤ sA) (hσ : 0 ≤ σ) (he : 0 ≤ e)
    (hK : 0 < sA + f + σ + e) (hrp : 0 < r + p)
    (hA : (f + σ + e) * A = sA * P)
    (hS : σ * P + (σ + e) * A = (r + p) * m)
    (hsum : P + A + m = 1) :
    A = arrearsShare sA f σ e * (1 - m) ∧ m = streetShare (lossRate sA f σ e) r p := by
  have hP : P = 1 - m - A := by linarith
  subst hP
  have hAK : A * (sA + f + σ + e) = sA * (1 - m) := by linarith
  refine ⟨?_, ?_⟩
  · unfold arrearsShare
    field_simp
    linarith
  · unfold streetShare lossRate arrearsShare
    have hb : 0 ≤ σ + e * (sA / (sA + f + σ + e)) := by positivity
    rw [eq_div_iff (by linarith)]
    field_simp
    linear_combination (-(sA + f + σ + e)) * hS + e * hAK

/-- Conversely, the values of `steady_state` balance the flows. -/
theorem steady_state_exists (hsA : 0 ≤ sA) (hσ : 0 ≤ σ) (he : 0 ≤ e)
    (hK : 0 < sA + f + σ + e) (hrp : 0 < r + p) :
    let m := streetShare (lossRate sA f σ e) r p
    let A := arrearsShare sA f σ e * (1 - m)
    let P := (1 - arrearsShare sA f σ e) * (1 - m)
    (f + σ + e) * A = sA * P ∧ σ * P + (σ + e) * A = (r + p) * m ∧ P + A + m = 1 := by
  intro m A P
  have hb : 0 ≤ lossRate sA f σ e := by unfold lossRate arrearsShare; positivity
  have hden : 0 < lossRate sA f σ e + r + p := by linarith
  refine ⟨?_, ?_, by ring⟩
  · simp only [A, P, arrearsShare]
    field_simp
    ring
  · have hS : σ * P + (σ + e) * A = lossRate sA f σ e * (1 - m) := by
      simp only [A, P, lossRate]; ring
    rw [hS]
    simp only [m, streetShare]
    generalize lossRate sA f σ e = b at hden ⊢
    field_simp
    ring

end SteadyState

/-! ## How the share in arrears and the loss rate depend on the rates -/

section Rates

variable {sA f σ e : ℝ}

lemma arrearsShare_nonneg (hsA : 0 ≤ sA) (hf : 0 ≤ f) (hσ : 0 ≤ σ) (he : 0 ≤ e) :
    0 ≤ arrearsShare sA f σ e := by
  unfold arrearsShare; positivity

/-- When nobody loses their home (`σ = e = 0`) and the unemployed cannot pay their
rent, the share in arrears is the unemployment rate `s / (s + f)`. -/
theorem arrearsShare_unemployment (s f : ℝ) : arrearsShare s f 0 0 = s / (s + f) := by
  simp [arrearsShare]

lemma lossRate_nonneg (hsA : 0 ≤ sA) (hf : 0 ≤ f) (hσ : 0 ≤ σ) (he : 0 ≤ e) :
    0 ≤ lossRate sA f σ e := by
  unfold lossRate arrearsShare; positivity

lemma le_lossRate (hsA : 0 ≤ sA) (hf : 0 ≤ f) (hσ : 0 ≤ σ) (he : 0 ≤ e) :
    σ ≤ lossRate sA f σ e := by
  unfold lossRate
  have := arrearsShare_nonneg hsA hf hσ he
  nlinarith

/-- Nobody in arrears, nobody evicted: only the other causes remain. -/
theorem lossRate_no_arrears (f σ e : ℝ) : lossRate 0 f σ e = σ := by
  simp [lossRate, arrearsShare]

/-- Households lose their home if and only if something else than arrears makes them
(`σ > 0`), or households fall into arrears and are evicted (`sA > 0` and `e > 0`). -/
theorem lossRate_pos_iff (hsA : 0 ≤ sA) (hf : 0 ≤ f) (hσ : 0 ≤ σ) (he : 0 ≤ e) :
    0 < lossRate sA f σ e ↔ 0 < σ ∨ (0 < sA ∧ 0 < e) := by
  unfold lossRate arrearsShare
  constructor
  · intro h
    rcases eq_or_lt_of_le hσ with hσ0 | hσ0
    · right
      subst hσ0
      rcases eq_or_lt_of_le hsA with hs | hs
      · subst hs; simp at h
      rcases eq_or_lt_of_le he with he0 | he0
      · subst he0; simp at h
      exact ⟨hs, he0⟩
    · exact Or.inl hσ0
  · rintro (h | ⟨hs, he'⟩)
    · have : 0 ≤ e * (sA / (sA + f + σ + e)) := by positivity
      linarith
    · have : 0 < e * (sA / (sA + f + σ + e)) := mul_pos he' (div_pos hs (by linarith))
      linarith

/-- Faster evictions make households lose their home faster. -/
theorem lossRate_mono_e (hsA : 0 ≤ sA) (hc : 0 < sA + f + σ) {e e' : ℝ} (he : 0 ≤ e)
    (hee : e ≤ e') : lossRate sA f σ e ≤ lossRate sA f σ e' := by
  unfold lossRate arrearsShare
  have h1 : 0 < sA + f + σ + e := by linarith
  have h2 : 0 < sA + f + σ + e' := by linarith
  have : e * (sA / (sA + f + σ + e)) ≤ e' * (sA / (sA + f + σ + e')) := by
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ h1 h2]
    nlinarith [mul_nonneg (mul_nonneg hsA hc.le) (sub_nonneg.mpr hee)]
  linarith

/-- Falling into arrears more often makes households lose their home faster. -/
theorem lossRate_mono_sA (hf : 0 ≤ f) (hσ : 0 ≤ σ) (he : 0 ≤ e) {sA sA' : ℝ}
    (hsA : 0 ≤ sA) (hss : sA ≤ sA') : lossRate sA f σ e ≤ lossRate sA' f σ e := by
  unfold lossRate arrearsShare
  rcases eq_or_lt_of_le (show 0 ≤ f + σ + e by positivity) with h0 | h0
  · -- `f = σ = e = 0`: both sides are `σ`
    have he0 : e = 0 := by linarith
    have hσ0 : σ = 0 := by linarith
    subst he0; subst hσ0; simp
  have h1 : 0 < sA + f + σ + e := by linarith
  have h2 : 0 < sA' + f + σ + e := by linarith
  have : sA / (sA + f + σ + e) ≤ sA' / (sA' + f + σ + e) := by
    rw [div_le_div_iff₀ h1 h2]
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hss)]
  nlinarith

/-- Finding a job faster makes households lose their home more slowly. -/
theorem lossRate_anti_f (hsA : 0 ≤ sA) (he : 0 ≤ e) {f f' : ℝ}
    (hc : 0 < sA + f + σ + e) (hff : f ≤ f') : lossRate sA f' σ e ≤ lossRate sA f σ e := by
  unfold lossRate arrearsShare
  have : sA / (sA + f' + σ + e) ≤ sA / (sA + f + σ + e) :=
    div_le_div_of_nonneg_left hsA hc (by linarith)
  nlinarith

end Rates

/-! ## How the share in the street depends on the rates -/

section Street

variable {b r p : ℝ}

lemma streetShare_nonneg (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : 0 ≤ p) : 0 ≤ streetShare b r p := by
  unfold streetShare; positivity

lemma streetShare_lt_one (hb : 0 ≤ b) (hrp : 0 < r + p) : streetShare b r p < 1 := by
  unfold streetShare
  rw [div_lt_one (by linarith)]
  linarith

/-- The odds of being in the street are the rate of losing one's home times the mean
time spent in the street, `1 / (r + p)`. -/
theorem streetShare_odds (hb : 0 ≤ b) (hrp : 0 < r + p) :
    streetShare b r p / (1 - streetShare b r p) = b / (r + p) := by
  unfold streetShare
  have h : 0 < b + r + p := by linarith
  rw [one_sub_div h.ne', div_div_div_cancel_right₀ h.ne']
  ring_nf

theorem streetShare_pos_iff (hb : 0 ≤ b) (hrp : 0 < r + p) :
    0 < streetShare b r p ↔ 0 < b := by
  unfold streetShare
  exact div_pos_iff_of_pos_right (by linarith)

/-- More people losing their home means more people in the street. -/
theorem streetShare_mono_b (hrp : 0 < r + p) {b b' : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') :
    streetShare b r p ≤ streetShare b' r p := by
  unfold streetShare
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Rehousing faster means fewer people in the street. -/
theorem streetShare_anti_r (hb : 0 ≤ b) (hrp : 0 < r + p) {r' : ℝ} (hrr : r ≤ r') :
    streetShare b r' p ≤ streetShare b r p := by
  unfold streetShare
  exact div_le_div_of_nonneg_left hb (by linarith) (by linarith)

/-- A higher death rate means fewer people in the street: they leave it by dying. -/
theorem streetShare_anti_p (hb : 0 ≤ b) (hrp : 0 < r + p) {p' : ℝ} (hpp : p ≤ p') :
    streetShare b r p' ≤ streetShare b r p := by
  unfold streetShare
  exact div_le_div_of_nonneg_left hb (by linarith) (by linarith)

/-- Rehousing fast enough makes the share in the street as small as we like. -/
theorem streetShare_small (hb : 0 ≤ b) (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 ≤ r ∧ streetShare b r p < ε := by
  refine ⟨b / ε, by positivity, ?_⟩
  unfold streetShare
  rcases eq_or_lt_of_le hb with h | h
  · subst h; simpa using hε
  · rw [div_lt_iff₀ (by positivity)]
    have : ε * (b + b / ε + p) = ε * b + b + ε * p := by field_simp
    rw [this]
    nlinarith

end Street

/-! ## Rehoused without the means to pay: recurrence

Suppose people leave the street at rate `x` into a home they can pay for, and at
rate `y` into a home they cannot pay for, so that they start in arrears. -/

section Recurrence

/-- Share in the street when people leave it at rate `x` into paying and `y` into arrears. -/
noncomputable def streetShareGen (sA f σ e x y : ℝ) : ℝ :=
  (σ * (sA + f + σ + e) + e * sA) /
    (σ * (sA + f + σ + e) + e * sA + x * (sA + f + σ + e) + y * (sA + f + σ))

variable {sA f σ e x y P A m : ℝ}

/-- The balance equations of the variant determine the share in the street. -/
theorem steady_state_gen (hsA : 0 ≤ sA) (hσ : 0 ≤ σ) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hc : 0 < sA + f + σ) (hxy : 0 < x + y)
    (hA : (f + σ + e) * A = sA * P + y * m)
    (hS : σ * P + (σ + e) * A = (x + y) * m)
    (hsum : P + A + m = 1) :
    m = streetShareGen sA f σ e x y := by
  have hP : P = 1 - m - A := by linarith
  subst hP
  unfold streetShareGen
  have hden : 0 < σ * (sA + f + σ + e) + e * sA + x * (sA + f + σ + e) + y * (sA + f + σ) := by
    have : 0 < (x + y) * (sA + f + σ) := mul_pos hxy hc
    have : 0 ≤ σ * (sA + f + σ + e) + e * sA + x * e := by positivity
    nlinarith
  rw [eq_div_iff hden.ne']
  linear_combination (-(sA + f + σ + e)) * hS + e * hA

/-- With nobody rehoused into arrears, the variant is the model itself. -/
theorem streetShareGen_zero (hK : 0 < sA + f + σ + e)
    (x : ℝ) : streetShareGen sA f σ e x 0 = streetShare (lossRate sA f σ e) x 0 := by
  unfold streetShareGen streetShare lossRate arrearsShare
  field_simp
  ring

/-- **Recurrence.** At the same total speed of rehousing, rehousing people into homes
they cannot pay for leaves more people in the street than rehousing them into homes
they can pay for. -/
theorem recurrence (hsA : 0 ≤ sA) (hσ : 0 ≤ σ) (he : 0 ≤ e) (hc : 0 < sA + f + σ)
    {x y x' y' : ℝ} (hx' : 0 ≤ x') (hxy : 0 < x' + y')
    (htot : x + y = x' + y') (hyy : y ≤ y') :
    streetShareGen sA f σ e x y ≤ streetShareGen sA f σ e x' y' := by
  unfold streetShareGen
  have hN : 0 ≤ σ * (sA + f + σ + e) + e * sA := by positivity
  have hden' : 0 < σ * (sA + f + σ + e) + e * sA + x' * (sA + f + σ + e) + y' * (sA + f + σ) := by
    have : 0 < (x' + y') * (sA + f + σ) := mul_pos hxy hc
    have : 0 ≤ x' * e := by positivity
    nlinarith
  apply div_le_div_of_nonneg_left hN hden'
  -- the denominators differ by `(y' - y) * e ≥ 0`
  have : x = x' + y' - y := by linarith
  subst this
  nlinarith [mul_nonneg (sub_nonneg.mpr hyy) he]

end Recurrence

/-! ## A chronic stage

People who arrive in the street are first in a *recent* stage, which they leave at rate
`ℓ₁` (rehoused or dead), or by becoming *chronic* at rate `χ`: the street damages health,
papers get lost, addictions start. Chronic people leave the street at rate `ℓ₂`. With
`m₁` and `m₂` the shares of households in each stage, the flows into and out of each
stage balance. -/

section Chronic

/-- Mean time spent in the street when there is a chronic stage. -/
noncomputable def chronicTime (ℓ₁ ℓ₂ χ : ℝ) : ℝ := 1 / (ℓ₁ + χ) + χ / ((ℓ₁ + χ) * ℓ₂)

variable {b ℓ₁ ℓ₂ χ m₁ m₂ : ℝ}

/-- The share in the street is still given by the rate of losing one's home times the
mean time spent in the street: `m = b (1 - m) T`. -/
theorem chronic_odds (hℓ₁χ : 0 < ℓ₁ + χ) (hℓ₂ : 0 < ℓ₂)
    (h1 : b * (1 - (m₁ + m₂)) = (ℓ₁ + χ) * m₁) (h2 : χ * m₁ = ℓ₂ * m₂) :
    m₁ + m₂ = b * (1 - (m₁ + m₂)) * chronicTime ℓ₁ ℓ₂ χ := by
  unfold chronicTime
  rw [h1]
  have hm₂ : m₂ = χ * m₁ / ℓ₂ := by rw [eq_div_iff hℓ₂.ne']; linarith
  rw [hm₂]
  field_simp

/-- Of the people who leave the recent stage, a fraction `χ / (ℓ₁ + χ)` become chronic. -/
theorem chronic_entry_share (hm₁ : 0 < m₁) (hℓ₁χ : 0 < ℓ₁ + χ) :
    χ * m₁ / (ℓ₁ * m₁ + χ * m₁) = χ / (ℓ₁ + χ) := by
  rw [div_eq_div_iff (by nlinarith) hℓ₁χ.ne']
  ring

/-- Of the people in the street at a given moment, a fraction `χ / (χ + ℓ₂)` are chronic. -/
theorem chronic_stock_share (hm₁ : 0 < m₁) (hℓ₂ : 0 < ℓ₂) (hχ : 0 ≤ χ)
    (h2 : χ * m₁ = ℓ₂ * m₂) : m₂ / (m₁ + m₂) = χ / (χ + ℓ₂) := by
  have hm₂ : m₂ = χ * m₁ / ℓ₂ := by field_simp; linarith
  subst hm₂
  field_simp
  ring

/-- If the chronic leave the street more slowly than the others (`ℓ₂ < ℓ₁`), they are a
larger share of the people in the street at a given moment than of the people arriving. -/
theorem chronic_overrepresented (hχ : 0 < χ) (hℓ₂ : 0 < ℓ₂) (hℓ : ℓ₂ < ℓ₁) :
    χ / (ℓ₁ + χ) < χ / (χ + ℓ₂) :=
  div_lt_div_of_pos_left hχ (by linarith) (by linarith)

/-- The example of the page: 10% of arrivals become chronic, and they are 5/6 of the
people in the street. -/
theorem chronic_example :
    (1 / 10 : ℝ) / (9 / 10 + 1 / 10) = 1 / 10 ∧ (1 / 10 : ℝ) / (1 / 10 + 1 / 50) = 5 / 6 := by
  norm_num

end Chronic

/-! ## Offers that may be refused

The public system makes offers of housing at rate `o`, each accepted with probability `α`,
on top of a rate `r₀` of leaving the street in other ways. -/

section Offers

variable {b r₀ p α : ℝ}

/-- If an offer is accepted with some probability `α > 0`, making offers often enough
makes the share in the street as small as we like. -/
theorem offers_small (hb : 0 ≤ b) (hr₀ : 0 ≤ r₀) (hp : 0 ≤ p) (hα : 0 < α) {ε : ℝ}
    (hε : 0 < ε) : ∃ o, 0 ≤ o ∧ streetShare b (r₀ + α * o) p < ε := by
  obtain ⟨r, hr, h⟩ := streetShare_small hb (show 0 ≤ r₀ + p by linarith) hε
  refine ⟨r / α, by positivity, ?_⟩
  have : streetShare b (r₀ + α * (r / α)) p = streetShare b r (r₀ + p) := by
    unfold streetShare
    rw [mul_div_cancel₀ r hα.ne']
    ring_nf
  rwa [this]

/-- If every offer is refused (`α = 0`), making more offers changes nothing. -/
theorem offers_refused (b r₀ p o : ℝ) : streetShare b (r₀ + 0 * o) p = streetShare b r₀ p := by
  simp

end Offers

end Homelessness

end
