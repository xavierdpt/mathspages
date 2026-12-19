module

public import Mathlib

/-!
# Who receives a housing benefit?

Tenants receive an aid `s` per unit of housing, so they pay `p - s` when the
rent is `p`. Demand is linear in what they pay, `a - b * (p - s)`, and supply
is linear in the rent, `c + e * p`, with `b > 0` and `e ≥ 0`.
-/

@[expose] public section

namespace Homelessness

/-- The rent at which demand equals supply. -/
noncomputable def eqRent (a b c e s : ℝ) : ℝ := (a - c + b * s) / (b + e)

variable {a b c e s p : ℝ}

theorem eqRent_clears (hbe : 0 < b + e) :
    a - b * (eqRent a b c e s - s) = c + e * eqRent a b c e s := by
  unfold eqRent
  field_simp
  ring

theorem eqRent_unique (hbe : 0 < b + e) (h : a - b * (p - s) = c + e * p) :
    p = eqRent a b c e s := by
  unfold eqRent
  rw [eq_div_iff hbe.ne']
  linarith

/-- The aid raises the rent by `b / (b + e)` times the aid: this share goes
to the owners. -/
theorem rent_rise (hbe : 0 < b + e) :
    eqRent a b c e s - eqRent a b c e 0 = b / (b + e) * s := by
  unfold eqRent
  field_simp
  ring

/-- The owners' share is between `0` and `1`. -/
theorem owners_share_mem (hb : 0 < b) (he : 0 ≤ e) :
    0 < b / (b + e) ∧ b / (b + e) ≤ 1 :=
  ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

/-- If the number of units cannot change (`e = 0`), the rent rises by the
whole aid: tenants pay exactly what they paid before. -/
theorem rent_rise_fixed_supply (hb : 0 < b) :
    eqRent a b c 0 s - eqRent a b c 0 0 = s := by
  rw [rent_rise (by linarith), add_zero, div_self hb.ne', one_mul]

end Homelessness

end
