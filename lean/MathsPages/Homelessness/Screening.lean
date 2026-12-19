module

public import MathsPages.Homelessness.Scarcity

/-!
# Screening and vacancy

The owner of a unit can rent it at rent `R` to a tenant who defaults with
probability `d`, losing `L` on a default (unpaid rent, eviction, repairs). The
expected gain is `R * (1 - d) - d * L`. The upkeep and taxes paid on the unit
are the same whether it is rented or not, so they do not enter the comparison.

The owner rents only if this gain is at least the value `θ` of the best other
use of the unit. When that use is keeping the unit empty, `θ = V - t`, where
`V` is the value of an empty unit (to move into, to lend, to sell empty) and
`t` a tax on vacant units.
-/

@[expose] public section

namespace Homelessness

/-- Expected gain from renting to a tenant who defaults with probability `d`. -/
def rentGain (R L d : ℝ) : ℝ := R * (1 - d) - d * L

/-- The owner accepts the tenant when renting is worth at least `θ`. -/
def Accepts (R L θ d : ℝ) : Prop := θ ≤ rentGain R L d

lemma rentGain_eq (R L d : ℝ) : rentGain R L d = R - d * (R + L) := by
  unfold rentGain; ring

variable {R L L' θ θ' d d' : ℝ}

/-- A less risky tenant is accepted whenever a riskier one is. -/
theorem accepts_of_le_risk (hRL : 0 ≤ R + L) (hdd : d' ≤ d) (h : Accepts R L θ d) :
    Accepts R L θ d' := by
  unfold Accepts at *
  rw [rentGain_eq] at *
  nlinarith

/-- **Income threshold.** If the default risk `d y` falls as income `y` rises,
anyone richer than an accepted tenant is accepted too: the accepted incomes
form an upper set, so the owner effectively applies an income threshold. -/
theorem accepts_of_le_income {dy : ℝ → ℝ} (hd : Antitone dy) (hRL : 0 ≤ R + L)
    {y y' : ℝ} (hyy : y ≤ y') (h : Accepts R L θ (dy y)) : Accepts R L θ (dy y') :=
  accepts_of_le_risk hRL (hd hyy) h

/-- Lowering the loss on default never turns an accepted tenant away. Raising
it (for instance with slower evictions) can only make the owner stricter. -/
theorem accepts_of_le_loss (hd : 0 ≤ d) (hLL : L' ≤ L) (h : Accepts R L θ d) :
    Accepts R L' θ d := by
  unfold Accepts rentGain at *
  nlinarith

/-- Lowering the value of the alternative (a higher vacancy tax, a lower value
of keeping the unit empty) never turns an accepted tenant away. -/
theorem accepts_of_le_outside (hθ : θ' ≤ θ) (h : Accepts R L θ d) : Accepts R L θ' d :=
  le_trans hθ h

/-- A vacancy tax at least `V - rentGain` makes the owner prefer renting. -/
theorem accepts_with_tax {V t : ℝ} (ht : V - rentGain R L d ≤ t) : Accepts R L (V - t) d := by
  unfold Accepts; linarith

/-- With a guarantee that pays the rent when the tenant defaults, the owner
gets `R` whatever the tenant's risk (the loss on default becomes `-R`). -/
theorem rentGain_guaranteed (R d : ℝ) : rentGain R (-R) d = R := by
  unfold rentGain; ring

/-! ## Why lowering rents does not help

What an unemployed household can pay after subsistence is `β + a - c`: its benefit and
housing aid, minus the cost `c` of everything except housing. No owner rents below the
value `V - t` of keeping the unit empty. -/

/-- **No rent clears the market for the poorest.** If what an unemployed household can pay
is less than what an empty unit is worth to its owner, then at every rent that owners
accept, the unemployed cannot pay. -/
theorem no_rent_clears {β a c V t R : ℝ} (hgap : β + a - c < V - t) (hR : V - t ≤ R) :
    β + a < c + R := by
  linarith

/-- A vacancy tax at least `V - (β + a - c)` makes a rent the unemployed can pay acceptable
to owners. -/
theorem affordable_with_tax {β a c V t : ℝ} (ht : V - (β + a - c) ≤ t) :
    ∃ R, V - t ≤ R ∧ c + R ≤ β + a :=
  ⟨β + a - c, by linarith, by linarith⟩

/-! ## Faster evictions, smaller losses

When an eviction takes `1 / e` on average and the tenant pays nothing meanwhile, the
owner loses the rent for that time on top of fixed costs `L₀` (procedure, repairs). -/

/-- Loss on a default when evictions happen at rate `e`. -/
noncomputable def evictionLoss (L₀ R e : ℝ) : ℝ := L₀ + R / e

/-- When renting at a loss `L₀` would leave a margin over `θ`, owners accept an applicant of
risk `d` if and only if evictions are fast enough: `e` must be at least
`d R / (R - d (R + L₀) - θ)`. -/
theorem accepts_iff_fast {R L₀ θ d e : ℝ} (he : 0 < e)
    (hmargin : θ < R - d * (R + L₀)) :
    Accepts R (evictionLoss L₀ R e) θ d ↔ d * R / (R - d * (R + L₀) - θ) ≤ e := by
  unfold Accepts rentGain evictionLoss
  have hM : 0 < R - d * (R + L₀) - θ := by linarith
  rw [div_le_iff₀ hM]
  have key : R * (1 - d) - d * (L₀ + R / e) = R - d * (R + L₀) - d * R / e := by
    field_simp; ring
  rw [key]
  constructor
  · intro h
    have : d * R / e ≤ R - d * (R + L₀) - θ := by linarith
    rw [div_le_iff₀ he] at this
    linarith
  · intro h
    have : d * R / e ≤ R - d * (R + L₀) - θ := by
      rw [div_le_iff₀ he]; linarith
    linarith

/-! ## Surplus units do not prevent homelessness -/

open Finset

variable {α β : Type*} {people : Finset α} {units : Finset β}

/-- An allocation respects the owners' choices if every housed person lives
in a unit whose owner accepts them. -/
def Respects (acc : α → β → Prop) (A : Allocation people units) : Prop :=
  ∀ i ∈ A.housed, acc i (A.home i)

/-- A person refused by the owner of every unit is unhoused, in every
allocation that respects the owners' choices. -/
theorem refused_unhoused {acc : α → β → Prop} {A : Allocation people units}
    (hA : Respects acc A) {i : α} (hi : ∀ u ∈ units, ¬ acc i u) : i ∉ A.housed :=
  fun hmem => hi _ (A.maps hmem) (hA i hmem)

/-- **Surplus is not sufficient.** However many units there are, if every
owner refuses every person, nobody is housed. -/
theorem nobody_housed {acc : α → β → Prop} {A : Allocation people units}
    (hA : Respects acc A) (h : ∀ i ∈ people, ∀ u ∈ units, ¬ acc i u) : A.housed = ∅ :=
  eq_empty_of_forall_notMem fun i hi =>
    refused_unhoused hA (h i (A.sub hi)) hi

/-- Concretely: for every `H`, there is a market with one person and `H` units
in which, in every allocation respecting the owners' choices, the person is
unhoused. Here every owner values an empty unit at `V = 1` and the person
would default for sure (`d = 1`) with no loss beyond the unpaid rent. -/
theorem surplus_example (H : ℕ) :
    ∀ A : Allocation ({()} : Finset Unit) (univ : Finset (Fin H)),
      Respects (fun _ _ => Accepts 1 0 1 1) A → A.housed = ∅ := by
  intro A hA
  apply nobody_housed hA
  intro _ _ _ _ h
  unfold Accepts rentGain at h
  norm_num at h

end Homelessness

end
