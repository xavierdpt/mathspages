module

public import Mathlib

/-!
# Everybody wants it done, nobody wants to pay

The linear public goods game. Each of `n` players has an endowment `w` and
contributes `c i` to a common project. Every unit contributed returns `a` to
**each** player. Player `i` keeps what they did not contribute and receives
`a` times the total:

  `payoff c i = w - c i + a * ∑ j, c j`.

When `a < 1` (a unit given returns less than a unit to the giver) and
`a * n > 1` (it returns more than a unit to the group), not contributing is
best for each player, yet everyone is better off if all contribute.
-/

@[expose] public section

namespace Homelessness

open Finset

variable {n : ℕ}

/-- Payoff of player `i` when the contributions are `c`. -/
def payoff (a w : ℝ) (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  w - c i + a * ∑ j, c j

/-- The total splits into player `i`'s contribution and everyone else's. -/
lemma sum_split (c : Fin n → ℝ) (i : Fin n) :
    ∑ j, c j = c i + ∑ j ∈ univ.erase i, c j :=
  (add_sum_erase _ _ (mem_univ i)).symm

/-- Changing player `i`'s contribution to `x` changes their payoff by
`(1 - a) * (c i - x)`. -/
lemma payoff_update (a w : ℝ) (c : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    payoff a w (Function.update c i x) i = payoff a w c i + (1 - a) * (c i - x) := by
  have hrest : ∑ j ∈ univ.erase i, Function.update c i x j = ∑ j ∈ univ.erase i, c j :=
    sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
  simp only [payoff, sum_split (Function.update c i x) i, sum_split c i, hrest,
    Function.update_self]
  ring

/-- Contributing nothing is a dominant strategy: whatever the others do,
lowering one's own contribution to `0` never lowers one's payoff. -/
theorem zero_dominant {a w : ℝ} (ha : a ≤ 1) (c : Fin n → ℝ) (i : Fin n) (hc : 0 ≤ c i) :
    payoff a w c i ≤ payoff a w (Function.update c i 0) i := by
  rw [payoff_update]
  nlinarith

/-- A Nash equilibrium: no player gains by changing their own contribution
to another value in `[0, w]`. -/
def IsNash (a w : ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ i, ∀ x ∈ Set.Icc 0 w, payoff a w (Function.update c i x) i ≤ payoff a w c i

/-- When `a < 1`, the only Nash equilibrium (with contributions in `[0, w]`)
is that nobody contributes. -/
theorem nash_iff_zero {a w : ℝ} (ha : a < 1) (hw : 0 ≤ w) (c : Fin n → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc 0 w) : IsNash a w c ↔ c = 0 := by
  constructor
  · intro h
    funext i
    have := h i 0 ⟨le_rfl, hw⟩
    rw [payoff_update] at this
    have hci := (hc i).1
    have : (1 - a) * c i ≤ 0 := by linarith
    have : c i ≤ 0 := by
      by_contra hpos
      have : 0 < (1 - a) * c i := mul_pos (by linarith) (lt_of_not_ge hpos)
      linarith
    simp only [Pi.zero_apply]
    linarith
  · rintro rfl i x hx
    rw [payoff_update]
    have : (1 - a) * ((0 : Fin n → ℝ) i - x) ≤ 0 := by
      simp only [Pi.zero_apply, zero_sub]
      nlinarith [hx.1]
    linarith

/-- If everyone contributes everything, everyone gets `a * n * w`. -/
lemma payoff_all (a w : ℝ) (i : Fin n) :
    payoff a w (fun _ => w) i = a * n * w := by
  simp [payoff]
  ring

/-- If nobody contributes, everyone gets `w`. -/
lemma payoff_none (a w : ℝ) (i : Fin n) :
    payoff a w (fun _ => 0) i = w := by
  simp [payoff]

/-- When `a * n > 1`, everyone contributing gives **every** player more than
the equilibrium where nobody contributes. -/
theorem all_contribute_better {a w : ℝ} (han : 1 < a * n) (hw : 0 < w) (i : Fin n) :
    payoff a w (fun _ => 0) i < payoff a w (fun _ => w) i := by
  rw [payoff_all, payoff_none]
  nlinarith

end Homelessness

end
