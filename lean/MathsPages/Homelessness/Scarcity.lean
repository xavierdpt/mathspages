module

public import Mathlib

/-!
# Scarcity: a counting bound

An allocation houses some of the people, each in a dwelling of their own (a
household counts as one "person" here). Then at most as many people are housed
as there are dwellings, so at least `#people - #units` are not.
-/

@[expose] public section

namespace Homelessness

open Finset

/-- An allocation of `units` to some of the `people`: the `housed` ones live
in distinct units, `home i` being the unit of `i`. -/
structure Allocation {α β : Type*} (people : Finset α) (units : Finset β) where
  housed : Finset α
  home : α → β
  sub : housed ⊆ people
  maps : Set.MapsTo home housed units
  inj : Set.InjOn home housed

/-- Pigeonhole: `#people ≤ #unhoused + #units`. -/
theorem unhoused_ge {α β : Type*} [DecidableEq α] {people : Finset α} {units : Finset β}
    (A : Allocation people units) :
    people.card ≤ (people \ A.housed).card + units.card := by
  have h1 := card_le_card_of_injOn A.home A.maps A.inj
  have h2 := card_sdiff_add_card_eq_card A.sub
  omega

/-- **Local shortages.** Suppose nobody moves between regions, and region `j` has `N j`
people, `H j` dwellings and `U j` people without a home, with `N j ≤ U j + H j` (the
counting bound `unhoused_ge` in each region). Then at least `∑ (N j - H j)` people have no
home, the shortage of each region counting as `0` when it has a surplus. This is at least
the national shortage `(∑ N) - (∑ H)`, and can be positive when there is no national
shortage at all. -/
theorem regional_shortage {ι : Type*} (S : Finset ι) (N H U : ι → ℕ)
    (hU : ∀ j ∈ S, N j ≤ U j + H j) :
    (∑ j ∈ S, N j) - (∑ j ∈ S, H j) ≤ ∑ j ∈ S, (N j - H j) ∧
      ∑ j ∈ S, (N j - H j) ≤ ∑ j ∈ S, U j := by
  constructor
  · rw [tsub_le_iff_right, ← sum_add_distrib]
    exact sum_le_sum fun j _ => le_tsub_add
  · exact sum_le_sum fun j hj => tsub_le_iff_right.mpr (hU j hj)

/-- The example of the page: two regions of 100 people, with 80 and 150 dwellings. There
is no national shortage, but at least 20 people have no home. -/
theorem regional_example :
    ((100 : ℕ) - 80) + (100 - 150) = 20 ∧ (100 + 100 : ℕ) - (80 + 150) = 0 := by
  norm_num

end Homelessness

end
