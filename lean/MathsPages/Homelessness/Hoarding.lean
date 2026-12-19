module

public import Mathlib

/-!
# Precautionary hoarding: good and bad equilibria

Let `h` be the fraction of people without a home. Owners who see a larger `h`
feel more at risk and keep more spare units empty as insurance, which leaves
fewer units for others and raises `h` again. So the next value of `h` is
`F h` with `F` **increasing**, and an equilibrium is a fixed point of `F`.

By the Knaster–Tarski theorem, an increasing map of a complete lattice (such
as `[0, 1]`) has a least and a greatest fixed point. We add the dynamics:
starting from at or below the least one, `h` never rises above it; starting
from at or above the greatest one, it never falls below it.
-/

@[expose] public section

namespace Homelessness

open OrderHom

section General

variable {α : Type*} [CompleteLattice α] (F : α →o α)

/-- Every fixed point lies between the least and the greatest. -/
theorem fixed_between {x : α} (hx : F x = x) : lfp F ≤ x ∧ x ≤ gfp F :=
  ⟨lfp_le_fixed F hx, le_gfp F hx.ge⟩

/-- Starting at or below the least fixed point, we stay there. -/
theorem iterate_le_lfp {x : α} (hx : x ≤ lfp F) (k : ℕ) : F^[k] x ≤ lfp F := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc F (F^[k] x) ≤ F (lfp F) := F.mono ih
      _ = lfp F := map_lfp F

/-- Starting at or above the greatest fixed point, we stay there. -/
theorem gfp_le_iterate {x : α} (hx : gfp F ≤ x) (k : ℕ) : gfp F ≤ F^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc gfp F = F (gfp F) := (map_gfp F).symm
      _ ≤ F (F^[k] x) := F.mono ih

end General

/-! ## An example with two stable equilibria

Take one person per unit of population and `1.1` units: a surplus `m = 0.1`.
Owners keep empty, as insurance, spare units amounting to `2 h` per person,
up to a cap of `0.4`. The units left for living in are `1.1 - min (2 h) 0.4`,
so the fraction without a home becomes `max 0 (min (2 h) 0.4 - 0.1)`. -/

/-- The fraction without a home in the next round. -/
noncomputable def G (h : ℝ) : ℝ := max 0 (min (2 * h) (2 / 5) - 1 / 10)

theorem G_mono : Monotone G := fun x y hxy =>
  max_le_max le_rfl (sub_le_sub_right (min_le_min (by linarith) le_rfl) _)

theorem G_le (h : ℝ) : G h ≤ 3 / 10 :=
  max_le (by norm_num) (by linarith [min_le_right (2 * h) (2 / 5)])

theorem G_nonneg (h : ℝ) : 0 ≤ G h := le_max_left _ _

/-- The equilibria in `[0, 1]` are `0`, `1/10` and `3/10`. -/
theorem G_fixed_iff {h : ℝ} (h0 : 0 ≤ h) :
    G h = h ↔ h = 0 ∨ h = 1 / 10 ∨ h = 3 / 10 := by
  unfold G
  constructor
  · intro hG
    rcases le_total (2 * h) (2 / 5) with h1 | h1
    · rw [min_eq_left h1] at hG
      rcases le_total 0 (2 * h - 1 / 10) with h2 | h2
      · rw [max_eq_right h2] at hG; right; left; linarith
      · rw [max_eq_left h2] at hG; left; linarith
    · rw [min_eq_right h1] at hG
      rw [max_eq_right (by norm_num)] at hG
      right; right; linarith
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Below `1/10`, homelessness shrinks back towards `0`. -/
theorem G_lt_of_small {h : ℝ} (h0 : 0 < h) (h1 : h < 1 / 10) : G h < h := by
  unfold G
  apply max_lt h0
  linarith [min_le_left (2 * h) (2 / 5)]

/-- Between `1/10` and `3/10`, it grows towards `3/10` and never passes it:
a shock that pushes `h` above `1/10` sends the economy to the bad equilibrium. -/
theorem lt_G_of_middle {h : ℝ} (h1 : 1 / 10 < h) (h2 : h < 3 / 10) : h < G h := by
  unfold G
  apply lt_max_of_lt_right
  rcases le_total (2 * h) (2 / 5) with h3 | h3
  · rw [min_eq_left h3]; linarith
  · rw [min_eq_right h3]; linarith

end Homelessness

end
