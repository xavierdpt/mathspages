module

public import Mathlib

/-!
# Precautionary hoarding: good and bad equilibria

Let `m` be the share of households in the street. Owners who see a larger `m` feel more
at risk and keep more spare units empty as insurance, which leaves fewer units for
others and raises `m` again. So an equilibrium is a fixed point of an **increasing** map.

By the Knaster–Tarski theorem, an increasing map of a complete lattice (such as `[0, 1]`)
has a least and a greatest fixed point. We add the dynamics: starting from at or below
the least one, `m` never rises above it; starting from at or above the greatest one, it
never falls below it. And we compare two maps: lowering the map lowers both fixed points.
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

/-- **Lowering the map lowers the equilibria.** If `F ≤ G` everywhere, the least and the
greatest fixed points of `F` are below those of `G`. -/
theorem lfp_le_lfp {F G : α →o α} (hFG : F ≤ G) : lfp F ≤ lfp G :=
  lfp.monotone hFG

theorem gfp_le_gfp {F G : α →o α} (hFG : F ≤ G) : gfp F ≤ gfp G :=
  gfp.monotone hFG

end General

/-! ## An example with two stable equilibria

Take `1.1` dwellings per household: a surplus of `0.1`. Owners keep empty, as insurance,
spare units amounting to `2 m` per household, up to `0.4`. The units left to live in are
`1.1 - min (2 m) 0.4` per household, so the share in the street is at least
`min (2 m) 0.4 - 0.1`; it is also at least the share `m₀` that the flows alone leave in
the street (`streetShare`). The next share is the larger of the two. -/

/-- The share in the street in the next round. -/
noncomputable def G (m₀ m : ℝ) : ℝ := max m₀ (min (2 * m) (2 / 5) - 1 / 10)

variable {m₀ : ℝ}

theorem G_mono (m₀ : ℝ) : Monotone (G m₀) := fun x y hxy =>
  max_le_max le_rfl (sub_le_sub_right (min_le_min (by linarith) le_rfl) _)

theorem G_le (hm₀ : m₀ ≤ 3 / 10) (m : ℝ) : G m₀ m ≤ 3 / 10 :=
  max_le hm₀ (by linarith [min_le_right (2 * m) (2 / 5)])

theorem G_nonneg (hm₀ : 0 ≤ m₀) (m : ℝ) : 0 ≤ G m₀ m := le_trans hm₀ (le_max_left _ _)

/-- If `m₀ ≤ 1/10`, the equilibria are `m₀`, `1/10` and `3/10`. -/
theorem G_fixed_iff (hm₀ : m₀ ≤ 1 / 10) {m : ℝ} :
    G m₀ m = m ↔ m = m₀ ∨ m = 1 / 10 ∨ m = 3 / 10 := by
  unfold G
  constructor
  · intro hG
    rcases le_total (min (2 * m) (2 / 5) - 1 / 10) m₀ with h1 | h1
    · rw [max_eq_left h1] at hG
      left; exact hG.symm
    · rw [max_eq_right h1] at hG
      rcases le_total (2 * m) (2 / 5) with h2 | h2
      · rw [min_eq_left h2] at hG; right; left; linarith
      · rw [min_eq_right h2] at hG; right; right; linarith
  · rintro (h | h | h) <;> rw [h]
    · apply max_eq_left
      rcases le_total (2 * m₀) (2 / 5) with h2 | h2
      · rw [min_eq_left h2]; linarith
      · rw [min_eq_right h2]; linarith
    · rw [max_eq_right (by norm_num; linarith)]; norm_num
    · rw [max_eq_right (by norm_num; linarith)]; norm_num

/-- Between `m₀` and `1/10`, the share in the street shrinks back towards `m₀`. -/
theorem G_lt_of_small {m : ℝ} (h0 : m₀ < m) (h1 : m < 1 / 10) : G m₀ m < m := by
  unfold G
  apply max_lt h0
  linarith [min_le_left (2 * m) (2 / 5)]

/-- Between `1/10` and `3/10`, it grows towards `3/10`: a shock that pushes `m` above
`1/10` sends the economy to the bad equilibrium. -/
theorem lt_G_of_middle {m : ℝ} (h1 : 1 / 10 < m) (h2 : m < 3 / 10) : m < G m₀ m := by
  unfold G
  apply lt_max_of_lt_right
  rcases le_total (2 * m) (2 / 5) with h3 | h3
  · rw [min_eq_left h3]; linarith
  · rw [min_eq_right h3]; linarith

end Homelessness

end
