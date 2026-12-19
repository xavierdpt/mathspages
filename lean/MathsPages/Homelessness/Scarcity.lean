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

end Homelessness

end
