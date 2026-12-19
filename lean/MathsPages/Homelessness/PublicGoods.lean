module

public import Mathlib

/-!
# Everybody wants it done, nobody wants to pay

The linear public goods game. Each of `n` players has an endowment `w` and
contributes `x i` to a common project. Every unit contributed returns `γ` to
**each** player. Player `i` keeps what they did not contribute and receives
`γ` times the total:

  `payoff γ w x i = w - x i + γ * ∑ j, x j`.

When `γ < 1` (a unit given returns less than a unit to the giver) and
`γ * n > 1` (it returns more than a unit to the group), not contributing is
best for each player, yet everyone is better off if all contribute.

We then look at a compulsory contribution decided by a vote, and at regions that
each decide how many people to house when people in the street move between them.
-/

@[expose] public section

namespace Homelessness

open Finset

variable {n : ℕ}

/-- Payoff of player `i` when the contributions are `x`. -/
def payoff (γ w : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  w - x i + γ * ∑ j, x j

/-- The total splits into player `i`'s contribution and everyone else's. -/
lemma sum_split (x : Fin n → ℝ) (i : Fin n) :
    ∑ j, x j = x i + ∑ j ∈ univ.erase i, x j :=
  (add_sum_erase _ _ (mem_univ i)).symm

/-- Changing player `i`'s contribution to `y` changes their payoff by
`(1 - γ) * (x i - y)`. -/
lemma payoff_update (γ w : ℝ) (x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    payoff γ w (Function.update x i y) i = payoff γ w x i + (1 - γ) * (x i - y) := by
  have hrest : ∑ j ∈ univ.erase i, Function.update x i y j = ∑ j ∈ univ.erase i, x j :=
    sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
  simp only [payoff, sum_split (Function.update x i y) i, sum_split x i, hrest,
    Function.update_self]
  ring

/-- Contributing nothing is a dominant strategy: whatever the others do,
lowering one's own contribution to `0` never lowers one's payoff. -/
theorem zero_dominant {γ w : ℝ} (hγ : γ ≤ 1) (x : Fin n → ℝ) (i : Fin n) (hx : 0 ≤ x i) :
    payoff γ w x i ≤ payoff γ w (Function.update x i 0) i := by
  rw [payoff_update]
  nlinarith

/-- A Nash equilibrium: no player gains by changing their own contribution
to another value in `[0, w]`. -/
def IsNash (γ w : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, ∀ y ∈ Set.Icc 0 w, payoff γ w (Function.update x i y) i ≤ payoff γ w x i

/-- When `γ < 1`, the only Nash equilibrium (with contributions in `[0, w]`)
is that nobody contributes. -/
theorem nash_iff_zero {γ w : ℝ} (hγ : γ < 1) (hw : 0 ≤ w) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 w) : IsNash γ w x ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have := h i 0 ⟨le_rfl, hw⟩
    rw [payoff_update] at this
    have hxi := (hx i).1
    have : (1 - γ) * x i ≤ 0 := by linarith
    have : x i ≤ 0 := by
      by_contra hpos
      have : 0 < (1 - γ) * x i := mul_pos (by linarith) (lt_of_not_ge hpos)
      linarith
    simp only [Pi.zero_apply]
    linarith
  · rintro rfl i y hy
    rw [payoff_update]
    have : (1 - γ) * ((0 : Fin n → ℝ) i - y) ≤ 0 := by
      simp only [Pi.zero_apply, zero_sub]
      nlinarith [hy.1]
    linarith

/-- If everyone contributes `τ`, everyone gets `w + (γ * n - 1) * τ`. -/
lemma payoff_uniform (γ w τ : ℝ) (i : Fin n) :
    payoff γ w (fun _ => τ) i = w + (γ * n - 1) * τ := by
  simp [payoff]
  ring

/-- If everyone contributes everything, everyone gets `γ * n * w`. -/
lemma payoff_all (γ w : ℝ) (i : Fin n) :
    payoff γ w (fun _ => w) i = γ * n * w := by
  rw [payoff_uniform]
  ring

/-- If nobody contributes, everyone gets `w`. -/
lemma payoff_none (γ w : ℝ) (i : Fin n) :
    payoff γ w (fun _ => 0) i = w := by
  simp [payoff]

/-- When `γ * n > 1`, everyone contributing gives **every** player more than
the equilibrium where nobody contributes. -/
theorem all_contribute_better {γ w : ℝ} (hγn : 1 < γ * n) (hw : 0 < w) (i : Fin n) :
    payoff γ w (fun _ => 0) i < payoff γ w (fun _ => w) i := by
  rw [payoff_all, payoff_none]
  nlinarith

/-! ## Voting for a compulsory contribution

Instead of contributing voluntarily, the players vote on a tax `τ ∈ [0, w]` paid by
everyone. -/

/-- **Unanimity.** When `γ * n > 1`, every player's payoff increases with the tax: they
all prefer the largest tax to any smaller one, although none of them would contribute
voluntarily. -/
theorem uniform_tax_mono {γ w : ℝ} (hγn : 1 < γ * n) (i : Fin n) {τ τ' : ℝ} (hττ : τ < τ') :
    payoff γ w (fun _ => τ) i < payoff γ w (fun _ => τ') i := by
  rw [payoff_uniform, payoff_uniform]
  nlinarith

/-- Payoff of player `i` under a tax `τ` when each unit of the total returns `g i` to
player `i`: the project is worth more to some players than to others. -/
def payoffVal (g : Fin n → ℝ) (w τ : ℝ) (i : Fin n) : ℝ := w - τ + g i * (n * τ)

/-- Player `i` gains from the tax if and only if `g i * n > 1`. -/
theorem payoffVal_gain_iff (g : Fin n → ℝ) (w : ℝ) {τ : ℝ} (hτ : 0 < τ) (i : Fin n) :
    payoffVal g w 0 i < payoffVal g w τ i ↔ 1 < g i * n := by
  unfold payoffVal
  constructor <;> intro h <;> nlinarith

/-- The total payoff under a tax `τ`. -/
lemma sum_payoffVal (g : Fin n → ℝ) (w τ : ℝ) :
    ∑ i, payoffVal g w τ i = n * (w - τ) + n * τ * ∑ i, g i := by
  simp only [payoffVal, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul]
  ring

/-- The players together gain from the tax if and only if `∑ g i > 1`. -/
theorem total_gain_iff (g : Fin n → ℝ) (w : ℝ) {τ : ℝ} (hτ : 0 < τ) (hn : 0 < n) :
    ∑ i, payoffVal g w 0 i < ∑ i, payoffVal g w τ i ↔ 1 < ∑ i, g i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_payoffVal, sum_payoffVal]
  have hnτ : 0 < n * τ := by positivity
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    nlinarith
  · intro h
    nlinarith

/-- **A worthwhile tax can lose the vote.** Five players; the project is worth `9/10` per
unit to the first and `1/10` to each of the others. Together they gain (`∑ g = 13/10 > 1`),
but four players out of five lose (`g i * 5 = 1/2 < 1`). -/
theorem concentrated_benefits :
    let g : Fin 5 → ℝ := ![9 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10]
    1 < ∑ i, g i ∧ ∀ i, i ≠ 0 → g i * (5 : ℕ) < 1 := by
  intro g
  refine ⟨?_, ?_⟩
  · simp [g, Fin.sum_univ_five]
    norm_num
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    all_goals simp [g]; norm_num

/-! ## Regions

`J` regions each decide how many people to house, `y j`, at a cost `cH` per person. A
person housed is worth `B` to the country; when people in the street move between
regions, the benefit is shared equally among them. -/

/-- Payoff of region `j`. -/
noncomputable def regionPayoff {J : ℕ} (cH B : ℝ) (y : Fin J → ℝ) (j : Fin J) : ℝ :=
  -cH * y j + B / J * ∑ k, y k

/-- The regions play the public goods game with `γ = B / (J cH)`, up to the factor `cH`. -/
theorem regionPayoff_eq {J : ℕ} {cH : ℝ} (hc : 0 < cH) (B Y : ℝ) (y : Fin J → ℝ) (j : Fin J) :
    regionPayoff cH B y j = cH * (payoff (B / (J * cH)) Y y j - Y) := by
  unfold regionPayoff payoff
  field_simp
  ring

/-- If `B / J < cH`, housing nobody is a dominant strategy for each region. -/
theorem region_zero_dominant {J : ℕ} {cH B : ℝ} (hc : 0 < cH) (hJ : 0 < J) (hB : B / J ≤ cH)
    (y : Fin J → ℝ) (j : Fin J) (hy : 0 ≤ y j) :
    regionPayoff cH B y j ≤ regionPayoff cH B (Function.update y j 0) j := by
  rw [regionPayoff_eq hc B 0, regionPayoff_eq hc B 0]
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hγ : B / (J * cH) ≤ 1 := by
    rw [div_le_one (by positivity)]
    rw [div_le_iff₀ hJ'] at hB
    linarith
  exact mul_le_mul_of_nonneg_left (by linarith [zero_dominant (w := 0) hγ y j hy]) hc.le

/-- If `B > cH`, every region is better off when all regions house `Y` people than when
none does. -/
theorem regions_all_better {J : ℕ} {cH B Y : ℝ} (hBc : cH < B) (hY : 0 < Y)
    (j : Fin J) (hJ : 0 < J) :
    regionPayoff cH B (fun _ => 0) j < regionPayoff cH B (fun _ => Y) j := by
  unfold regionPayoff
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  nlinarith

/-- Without mobility, a region keeps the whole benefit of the people it houses, and
housing more people pays as soon as `B > cH`. -/
theorem region_alone_houses {cH B y y' : ℝ} (hBc : cH < B) (hyy : y < y') :
    -cH * y + B * y < -cH * y' + B * y' := by
  nlinarith

end Homelessness

end
