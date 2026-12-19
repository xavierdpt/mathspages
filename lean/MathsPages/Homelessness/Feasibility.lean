module

public import Mathlib

/-!
# A subsistence floor is feasible

If total output `Y` is at least `n * c`, where `c` is the cost of subsistence,
there is a way to share it out that gives each of the `n` people at least `c`.
Nothing about frictions, risks or incentives enters: this is only about whether
the resources exist.
-/

@[expose] public section

namespace Homelessness

open Finset

theorem floor_feasible {n : ℕ} (hn : 0 < n) {Y c : ℝ} (hY : (n : ℝ) * c ≤ Y) :
    ∃ x : Fin n → ℝ, ∑ i, x i = Y ∧ ∀ i, c ≤ x i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun _ => Y / n, ?_, fun _ => ?_⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [le_div_iff₀ hn']
    linarith

end Homelessness

end
