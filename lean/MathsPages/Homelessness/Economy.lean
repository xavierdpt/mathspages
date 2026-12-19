module

public import MathsPages.Homelessness.Flows
public import MathsPages.Homelessness.Screening
public import MathsPages.Homelessness.Hoarding

/-!
# The whole model

An `Economy` gathers every parameter of the page. From them we derive:

* `sA`, the rate at which paying households fall into arrears: the rate `s` of losing
  one's job if the unemployed cannot pay subsistence and rent and the state does not
  guarantee rents, `0` otherwise;
* `b`, the rate at which housed households lose their home (`lossRate`);
* `r`, the rate at which people leave the street by being rehoused: by finding a job and
  then a unit (`fS`, if owners accept applicants with a job), by finding a unit directly
  (`μ`, if owners accept applicants without a job), and through the public system (`rP`);
* `flow`, the share in the street that the flows alone produce, `streetShare b r p`;
* the map `Γ m = max flow (1 - k + h m)`, whose fixed points are the equilibria: the
  share in the street is the larger of the flow term and of the shortage of dwellings
  left to live in, once spare units are kept empty.

The main theorems compare an economy without a state (`laissez_faire`) with one where the
state guarantees rents (`with_guarantee`).
-/

@[expose] public section

namespace Homelessness

/-- Every parameter of the model. Rates are per unit of time, amounts are per unit of
time and per household, and stocks are per household. -/
structure Economy where
  /-- rate of losing one's job -/
  s : ℝ
  /-- rate of finding a job, for a housed household -/
  f : ℝ
  /-- rate of losing one's home for reasons other than arrears -/
  σ : ℝ
  /-- rate of eviction of a household in arrears -/
  e : ℝ
  /-- unemployment benefit -/
  β : ℝ
  /-- housing aid -/
  a : ℝ
  /-- cost of subsistence, housing excluded -/
  c : ℝ
  /-- rent -/
  R : ℝ
  /-- value of an empty unit to its owner -/
  V : ℝ
  /-- tax on empty units -/
  t : ℝ
  /-- owner's loss when a tenant defaults -/
  L : ℝ
  /-- risk that an applicant with a job defaults later, when the unemployed cannot pay -/
  d : ℝ
  /-- rate of finding a job, for a person in the street -/
  fS : ℝ
  /-- rate at which a person in the street whom owners accept finds a unit -/
  μ : ℝ
  /-- rate of public rehousing -/
  rP : ℝ
  /-- death rate in the street -/
  p : ℝ
  /-- dwellings per household -/
  k : ℝ
  /-- spare units per household kept empty as insurance, given the share in the street -/
  h : ℝ → ℝ
  /-- whether the state guarantees rents -/
  guarantee : Bool
  s_nonneg : 0 ≤ s
  f_pos : 0 < f
  σ_nonneg : 0 ≤ σ
  e_nonneg : 0 ≤ e
  fS_nonneg : 0 ≤ fS
  μ_nonneg : 0 ≤ μ
  rP_nonneg : 0 ≤ rP
  p_pos : 0 < p
  h_mono : Monotone h
  h_nonneg : ∀ m, 0 ≤ h m
  h_le : ∀ m, h m ≤ k

namespace Economy

variable (E : Economy)

/-- The unemployed can pay subsistence and rent. -/
def CanPay : Prop := E.c + E.R ≤ E.β + E.a

/-- Nobody falls into arrears: the unemployed can pay, or the state guarantees rents. -/
def Covered : Prop := E.guarantee = true ∨ E.CanPay

open Classical in
/-- Rate at which paying households fall into arrears. -/
noncomputable def sA : ℝ := if E.Covered then 0 else E.s

open Classical in
/-- The loss on a default as the owner sees it: with a guarantee, the guarantor pays the
rent, which amounts to a loss of `-R`. -/
noncomputable def lossSeen : ℝ := if E.guarantee = true then -E.R else E.L

open Classical in
/-- Default risk of an applicant without a job: `0` if they can pay, `1` otherwise. -/
noncomputable def riskU : ℝ := if E.CanPay then 0 else 1

open Classical in
/-- Default risk of an applicant with a job: `0` if losing the job later would not stop
them paying, `d` otherwise. -/
noncomputable def riskE : ℝ := if E.CanPay then 0 else E.d

/-- Owners accept applicants without a job. -/
def AcceptsU : Prop := Accepts E.R E.lossSeen (E.V - E.t) E.riskU

/-- Owners accept applicants with a job. -/
def AcceptsE : Prop := Accepts E.R E.lossSeen (E.V - E.t) E.riskE

open Classical in
/-- Rate of leaving the street by being rehoused. -/
noncomputable def r : ℝ :=
  (if E.AcceptsE then E.fS else 0) + (if E.AcceptsU then E.μ else 0) + E.rP

/-- Rate at which housed households lose their home. -/
noncomputable def b : ℝ := lossRate E.sA E.f E.σ E.e

/-- Share in the street that the flows alone produce. -/
noncomputable def flow : ℝ := streetShare E.b E.r E.p

/-- The next share in the street, given the current one `m`. -/
noncomputable def Γ (m : ℝ) : ℝ := max E.flow (1 - E.k + E.h m)

/-- An equilibrium: a share in the street that reproduces itself. -/
def IsEquilibrium (m : ℝ) : Prop := E.Γ m = m

/-! ## Basic facts -/

lemma sA_nonneg : 0 ≤ E.sA := by
  unfold sA; split_ifs
  · exact le_rfl
  · exact E.s_nonneg

lemma sA_of_covered (h : E.Covered) : E.sA = 0 := by
  unfold sA; rw [ite_eq_left h]

lemma sA_of_not_covered (h : ¬E.Covered) : E.sA = E.s := by
  unfold sA; rw [ite_eq_right h]

lemma r_nonneg : 0 ≤ E.r := by
  unfold r
  have := E.fS_nonneg; have := E.μ_nonneg; have := E.rP_nonneg
  split_ifs <;> linarith

lemma r_add_p_pos : 0 < E.r + E.p := by
  have := E.r_nonneg; have := E.p_pos; linarith

lemma b_nonneg : 0 ≤ E.b :=
  lossRate_nonneg E.sA_nonneg E.f_pos.le E.σ_nonneg E.e_nonneg

lemma σ_le_b : E.σ ≤ E.b :=
  le_lossRate E.sA_nonneg E.f_pos.le E.σ_nonneg E.e_nonneg

lemma flow_nonneg : 0 ≤ E.flow :=
  streetShare_nonneg E.b_nonneg E.r_nonneg E.p_pos.le

lemma flow_lt_one : E.flow < 1 :=
  streetShare_lt_one E.b_nonneg E.r_add_p_pos

lemma Γ_mono : Monotone E.Γ := fun _ _ hxy =>
  max_le_max le_rfl (by linarith [E.h_mono hxy])

lemma Γ_nonneg (m : ℝ) : 0 ≤ E.Γ m := le_trans E.flow_nonneg (le_max_left _ _)

lemma Γ_le_one (m : ℝ) : E.Γ m ≤ 1 :=
  max_le E.flow_lt_one.le (by linarith [E.h_le m])

/-- **Floor and incentives.** When nobody falls into arrears, households lose their home
at rate `σ`, whatever the rates at which jobs are lost and found. -/
theorem b_of_covered (h : E.Covered) : E.b = E.σ := by
  unfold b; rw [E.sA_of_covered h, lossRate_no_arrears]

/-- The flow term is the share in the street of the steady state of the flows. -/
theorem flow_steady_state {P A m : ℝ} (hA : (E.f + E.σ + E.e) * A = E.sA * P)
    (hS : E.σ * P + (E.σ + E.e) * A = (E.r + E.p) * m) (hsum : P + A + m = 1) :
    m = E.flow := by
  have hK : 0 < E.sA + E.f + E.σ + E.e := by
    have := E.sA_nonneg; have := E.f_pos; have := E.σ_nonneg; have := E.e_nonneg; linarith
  exact (steady_state E.sA_nonneg E.σ_nonneg E.e_nonneg hK E.r_add_p_pos hA hS hsum).2

/-! ## Equilibria -/

variable {E}

/-- Every equilibrium has at least the flow term in the street. -/
theorem flow_le {m : ℝ} (hm : E.IsEquilibrium m) : E.flow ≤ m :=
  hm ▸ le_max_left _ _

/-- Every equilibrium has at least the shortage of dwellings left to live in. -/
theorem shortage_le {m : ℝ} (hm : E.IsEquilibrium m) : 1 - E.k + E.h m ≤ m :=
  calc 1 - E.k + E.h m ≤ E.Γ m := le_max_right _ _
    _ = m := hm

/-- **Counting bound.** Every equilibrium has at least `1 - k` in the street. -/
theorem counting {m : ℝ} (hm : E.IsEquilibrium m) : 1 - E.k ≤ m := by
  have := shortage_le hm; have := E.h_nonneg m; linarith

/-- An equilibrium is the flow term, or the shortage, whichever is larger. -/
theorem equilibrium_iff {m : ℝ} : E.IsEquilibrium m ↔ m = max E.flow (1 - E.k + E.h m) :=
  eq_comm

variable (E)

instance : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- `Γ` as an increasing map of `[0, 1]` to itself. -/
noncomputable def ΓI : Set.Icc (0 : ℝ) 1 →o Set.Icc (0 : ℝ) 1 where
  toFun m := ⟨E.Γ m, E.Γ_nonneg m, E.Γ_le_one m⟩
  monotone' := fun _ _ hxy => E.Γ_mono hxy

/-- **Equilibria exist.** There is a least and a greatest equilibrium in `[0, 1]`
(Knaster–Tarski). -/
theorem equilibria_exist : ∃ mLeast mGreatest : ℝ,
    E.IsEquilibrium mLeast ∧ E.IsEquilibrium mGreatest ∧
    ∀ m ∈ Set.Icc (0 : ℝ) 1, E.IsEquilibrium m → mLeast ≤ m ∧ m ≤ mGreatest := by
  refine ⟨(OrderHom.lfp E.ΓI).val, (OrderHom.gfp E.ΓI).val, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (OrderHom.map_lfp E.ΓI)
  · exact congrArg Subtype.val (OrderHom.map_gfp E.ΓI)
  · intro m hm hfix
    have hfix' : E.ΓI ⟨m, hm⟩ = ⟨m, hm⟩ := Subtype.ext hfix
    exact ⟨OrderHom.lfp_le_fixed _ hfix', OrderHom.le_gfp _ hfix'.ge⟩

/-- **Hoarding.** Two economies that differ only in their spare units: the one that keeps
fewer has a lower `Γ`, hence lower least and greatest equilibria (`lfp_le_lfp`,
`gfp_le_gfp`). -/
theorem ΓI_le (E' : Economy) (hflow : E.flow = E'.flow) (hk : E.k = E'.k)
    (hh : ∀ m, E.h m ≤ E'.h m) : E.ΓI ≤ E'.ΓI := fun m => by
  change E.Γ m ≤ E'.Γ m
  unfold Γ
  rw [hflow, hk]
  exact max_le_max le_rfl (by linarith [hh m])

/-- If the surplus of dwellings covers the spare units at every share (`h ≤ k - 1`), the
flow term is the only equilibrium. -/
theorem unique_of_surplus (hk : ∀ m, E.h m ≤ E.k - 1) {m : ℝ} :
    E.IsEquilibrium m ↔ m = E.flow := by
  unfold IsEquilibrium Γ
  rw [max_eq_left (by linarith [hk m, E.flow_nonneg])]
  exact eq_comm

/-- The example of the page: `1.1` dwellings per household and spare units `min (2 m) 0.4`
(at least `0`). Then `Γ` is the map `G` of the hoarding example, with `m₀` the flow term. -/
theorem Γ_example (hk : E.k = 11 / 10) (hh : E.h = fun m => max 0 (min (2 * m) (2 / 5))) :
    E.Γ = G E.flow := by
  funext m
  unfold Γ G
  simp only [hk, hh]
  have h0 := E.flow_nonneg
  rcases le_total 0 (min (2 * m) (2 / 5)) with h1 | h1
  · rw [max_eq_right h1]; ring_nf
  · rw [max_eq_left h1, max_eq_left (by linarith), max_eq_left (by linarith)]

/-! ## Markets alone, and with a state -/

/-- **No rent clears the market for the poorest.** If what an unemployed household can pay
after subsistence is less than what an empty unit is worth to its owner, then at every rent
that owners accept, the unemployed cannot pay. -/
theorem not_canPay (hgap : E.β + E.a - E.c < E.V - E.t) (hR : E.V - E.t ≤ E.R) :
    ¬E.CanPay := by
  unfold CanPay
  have := no_rent_clears hgap hR
  linarith

/-- **Markets alone.** Without a rent guarantee and without public rehousing, when the
unemployed cannot pay subsistence and rent, and an owner loses something on a tenant who
never pays (`V - t + L > 0`), every equilibrium has a share in the street of at least
`b / (b + fS + p)`, with `b = lossRate s f σ e`: households fall into arrears when they
lose their job, and owners refuse applicants without a job. The bound does not involve
the number of dwellings `k`, the spare units `h`, nor the speed `μ` of finding a unit. -/
theorem laissez_faire (hg : E.guarantee = false) (hpay : ¬E.CanPay) (hrP : E.rP = 0)
    (hL : 0 < E.V - E.t + E.L) {m : ℝ} (hm : E.IsEquilibrium m) :
    streetShare (lossRate E.s E.f E.σ E.e) E.fS E.p ≤ m := by
  have hcov : ¬E.Covered := by
    unfold Covered; rintro (h | h)
    · rw [hg] at h; exact Bool.false_ne_true h
    · exact hpay h
  have hb : E.b = lossRate E.s E.f E.σ E.e := by unfold b; rw [E.sA_of_not_covered hcov]
  have hU : ¬E.AcceptsU := by
    unfold AcceptsU Accepts riskU lossSeen rentGain
    rw [ite_eq_right hpay, hg]
    simp only [Bool.false_eq_true, ite_false]
    linarith
  have hr : E.r ≤ E.fS := by
    unfold r
    rw [ite_eq_right hU, hrP]
    split_ifs
    · linarith
    · linarith [E.fS_nonneg]
  calc streetShare (lossRate E.s E.f E.σ E.e) E.fS E.p
      ≤ streetShare (lossRate E.s E.f E.σ E.e) E.r E.p := by
        rw [← hb]; exact streetShare_anti_r E.b_nonneg E.r_add_p_pos hr
    _ = E.flow := by rw [← hb]; rfl
    _ ≤ m := flow_le hm

/-- The bound of `laissez_faire` is positive if and only if households lose their home for
other reasons (`σ > 0`), or lose their job and are evicted (`s > 0` and `e > 0`). -/
theorem laissez_faire_pos :
    0 < streetShare (lossRate E.s E.f E.σ E.e) E.fS E.p ↔ 0 < E.σ ∨ (0 < E.s ∧ 0 < E.e) := by
  rw [streetShare_pos_iff (lossRate_nonneg E.s_nonneg E.f_pos.le E.σ_nonneg E.e_nonneg)
    (by linarith [E.fS_nonneg, E.p_pos])]
  exact lossRate_pos_iff E.s_nonneg E.f_pos.le E.σ_nonneg E.e_nonneg

/-- **With a state.** With a rent guarantee, a rent at least what an empty unit is worth to
its owner after the vacancy tax, and a surplus of dwellings that covers the spare units,
there is exactly one equilibrium: `σ / (σ + fS + μ + rP + p)`. -/
theorem with_guarantee (hg : E.guarantee = true) (hR : E.V - E.t ≤ E.R)
    (hk : ∀ m, E.h m ≤ E.k - 1) {m : ℝ} :
    E.IsEquilibrium m ↔ m = E.σ / (E.σ + E.fS + E.μ + E.rP + E.p) := by
  have hcov : E.Covered := Or.inl hg
  have hloss : E.lossSeen = -E.R := by unfold lossSeen; rw [ite_eq_left hg]
  have hU : E.AcceptsU := by
    unfold AcceptsU Accepts; rw [hloss, rentGain_guaranteed]; exact hR
  have hE : E.AcceptsE := by
    unfold AcceptsE Accepts; rw [hloss, rentGain_guaranteed]; exact hR
  have hr : E.r = E.fS + E.μ + E.rP := by unfold r; rw [ite_eq_left hE, ite_eq_left hU]
  have hflow : E.flow = E.σ / (E.σ + E.fS + E.μ + E.rP + E.p) := by
    unfold flow streetShare; rw [E.b_of_covered hcov, hr]; ring_nf
  rw [unique_of_surplus E hk, hflow]

/-- **Functional zero, first half.** If households lose their home for reasons nobody
controls (`σ > 0`), every equilibrium of every economy has people in the street. -/
theorem street_pos (hσ : 0 < E.σ) {m : ℝ} (hm : E.IsEquilibrium m) : 0 < m := by
  have hb : 0 < E.b := lt_of_lt_of_le hσ E.σ_le_b
  have : 0 < E.flow := (streetShare_pos_iff E.b_nonneg E.r_add_p_pos).mpr hb
  exact lt_of_lt_of_le this (flow_le hm)

/-- **Functional zero, second half.** Public rehousing fast enough makes the equilibrium of
`with_guarantee`, and the mean time spent in the street, as small as we like. -/
theorem functional_zero {σ fS μ p : ℝ} (hσ : 0 ≤ σ) (hfS : 0 ≤ fS) (hμ : 0 ≤ μ) (hp : 0 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ rP, 0 ≤ rP ∧ σ / (σ + fS + μ + rP + p) < ε ∧ 1 / (fS + μ + rP + p) < ε := by
  refine ⟨(σ + 2) / ε, by positivity, ?_, ?_⟩
  · have hεr : ε * ((σ + 2) / ε) = σ + 2 := by field_simp
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · have hεr : ε * ((σ + 2) / ε) = σ + 2 := by field_simp
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

end Economy

end Homelessness

end
