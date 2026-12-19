module

public import Mathlib

/-!
# Who receives a housing benefit?

Tenants receive an aid `a` per dwelling, so they pay `R - a` when the rent is `R`.
Demand is linear in what they pay, `κ₁ - δ * (R - a)`, and supply is linear in the rent,
`κ₂ + η * R`, with `δ > 0` and `η ≥ 0`. The coefficient `η` measures how fast new
dwellings appear when rents rise.

An unemployed tenant receives a benefit `β` and needs `c` for everything except
housing, so they can pay their rent when `β + a ≥ c + R`. We compute how the aid
changes the gap `c + R - β - a`.
-/

@[expose] public section

namespace Homelessness

/-- The rent at which demand equals supply. -/
noncomputable def eqRent (κ₁ δ κ₂ η a : ℝ) : ℝ := (κ₁ - κ₂ + δ * a) / (δ + η)

variable {κ₁ δ κ₂ η a R : ℝ}

theorem eqRent_clears (hδη : 0 < δ + η) :
    κ₁ - δ * (eqRent κ₁ δ κ₂ η a - a) = κ₂ + η * eqRent κ₁ δ κ₂ η a := by
  unfold eqRent
  field_simp
  ring

theorem eqRent_unique (hδη : 0 < δ + η) (h : κ₁ - δ * (R - a) = κ₂ + η * R) :
    R = eqRent κ₁ δ κ₂ η a := by
  unfold eqRent
  rw [eq_div_iff hδη.ne']
  linarith

/-- The aid raises the rent by `δ / (δ + η)` times the aid: this share goes
to the owners. -/
theorem rent_rise (hδη : 0 < δ + η) :
    eqRent κ₁ δ κ₂ η a - eqRent κ₁ δ κ₂ η 0 = δ / (δ + η) * a := by
  unfold eqRent
  field_simp
  ring

/-- The owners' share is between `0` and `1`. -/
theorem owners_share_mem (hδ : 0 < δ) (hη : 0 ≤ η) :
    0 < δ / (δ + η) ∧ δ / (δ + η) ≤ 1 :=
  ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

/-- If the number of dwellings cannot change (`η = 0`), the rent rises by the
whole aid: tenants pay exactly what they paid before. -/
theorem rent_rise_fixed_supply (hδ : 0 < δ) :
    eqRent κ₁ δ κ₂ 0 a - eqRent κ₁ δ κ₂ 0 0 = a := by
  rw [rent_rise (by linarith), add_zero, div_self hδ.ne', one_mul]

/-- The aid narrows the gap between what an unemployed tenant needs and what they have,
`c + R - β - a`, by only `η / (δ + η)` times the aid. -/
theorem gap_with_aid (hδη : 0 < δ + η) (β c : ℝ) :
    c + eqRent κ₁ δ κ₂ η a - β - a = (c + eqRent κ₁ δ κ₂ η 0 - β) - η / (δ + η) * a := by
  have h := rent_rise (κ₁ := κ₁) (κ₂ := κ₂) (a := a) hδη
  have : η / (δ + η) = 1 - δ / (δ + η) := by field_simp; ring
  rw [this]
  linarith

/-- If the number of dwellings cannot change, the aid does not narrow the gap at all. -/
theorem gap_fixed_supply (hδ : 0 < δ) (β c : ℝ) :
    c + eqRent κ₁ δ κ₂ 0 a - β - a = c + eqRent κ₁ δ κ₂ 0 0 - β := by
  have := rent_rise_fixed_supply (κ₁ := κ₁) (κ₂ := κ₂) (a := a) hδ
  linarith

end Homelessness

end
