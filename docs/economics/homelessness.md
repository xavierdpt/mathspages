# Is homelessness mathematically necessary?

Every country has people without a home, and people who die in the street, despite a productivity that no earlier society came close to. Is this a law of nature, like a conservation law, or the result of choices that could be made differently?

This page builds **one model** of an economy, with households, owners of dwellings and a state, and proves what follows from it. The model is not meant to be realistic. It puts the mechanisms usually blamed for homelessness (unemployment, rents, evictions, landlords who choose their tenants, empty dwellings, housing benefits, illness, death) into a single formula, where each one is a parameter. Then we can ask precise questions: under these assumptions, is a positive number of people without a home *forced*? What does it depend on? What would remove it?

The answer, in short:

- The share of households in the street is the larger of two terms. A **flow term** depends on how often households lose their home and how long they stay in the street. A **stock term** depends on how many dwellings there are and how many are kept empty.
- Some homelessness is forced, as some unemployment is: as long as households lose their home for reasons nobody controls, such as illness, violence or a fire, there are people in the street at every moment. But their number, and the time each one spends in the street, can be made as small as we like.
- The resources are not the problem: a subsistence floor for everyone is feasible. The number of dwellings matters only for the stock term: in a market of private owners, the flow term does not depend on it at all.
- In such a market, the flow term is large because two links are open: households who lose their job and cannot pay their rent are evicted, and owners refuse applicants who cannot pay. Lower rents cannot close these links when the poorest cannot pay what an empty dwelling is worth to its owner.
- What closes both links is an actor that **pools risks**, for instance by guaranteeing rents, and **can raise taxes** to pay for it. Nobody, individually, has an interest in paying for such an actor; a majority may vote against it even when it is worth more than it costs; and regions each leave the task to the others.

Every theorem on this page is also proved in [Lean](https://github.com/xavierdpt/mathspages/tree/main/lean/MathsPages/Homelessness), a language in which a computer checks each step of a proof. A link after each statement gives the name of the corresponding Lean theorem. The whole model is a single Lean structure, [`Economy`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Economy.lean), which holds every parameter of the page.

The numbers in the examples are chosen to make the computations readable, not taken from data.

## The model

### Three states

At each moment, each household is in one of three states:

- **paying**: it has a home and pays for it;
- **in arrears**: it has a home but can no longer pay for it;
- **in the street**: it has no home.

It moves from one state to another at the rates below. A rate $x$ means that in a short time $dt$, a fraction $x\,dt$ of the households in a state make the move.

<figure class="model-diagram">
<svg viewBox="0 0 560 300" width="560" role="img" aria-label="The three states, paying, in arrears and in the street, with the rates at which households move between them" style="max-width: 100%; height: auto;" fill="currentColor" font-size="16">
<defs>
<marker id="homelessness-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
<path d="M 0 0 L 10 5 L 0 10 z" fill="currentColor"/>
</marker>
</defs>
<g fill="none" stroke="currentColor" stroke-width="1.5">
<rect x="30" y="30" width="150" height="50" rx="8"/>
<rect x="380" y="30" width="150" height="50" rx="8"/>
<rect x="205" y="220" width="150" height="50" rx="8"/>
</g>
<g text-anchor="middle">
<text x="105" y="61">paying</text>
<text x="455" y="61">in arrears</text>
<text x="280" y="251">in the street</text>
</g>
<g fill="none" stroke="currentColor" stroke-width="1.5" marker-end="url(#homelessness-arrow)">
<path d="M 182 44 L 377 44"/>
<path d="M 378 66 L 184 66"/>
<path d="M 140 82 L 243 217"/>
<path d="M 420 82 L 317 217"/>
<path d="M 203 252 C 60 252, 30 170, 62 84"/>
</g>
<g font-style="italic" text-anchor="middle">
<text x="280" y="34">s<tspan font-size="12" dy="4">A</tspan></text>
<text x="280" y="88">f</text>
<text x="176" y="160">σ</text>
<text x="412" y="160">σ + e</text>
<text x="118" y="208">r + p</text>
</g>
</svg>
</figure>

| From | To | Rate | Why |
|---|---|---|---|
| paying | in arrears | $s_A$ | it loses its job, and its income without a job does not cover the rent |
| in arrears | paying | $f$ | it finds a job |
| in arrears | street | $e$ | it is evicted |
| paying or in arrears | street | $\sigma$ | anything else: illness, violence, a separation, a fire |
| street | paying | $r$ | it is rehoused |
| street | paying | $p$ | the person dies, and a new household takes the place |

The last line keeps the number of households constant. Leaving the street as a paying household is a simplification; a [section below](#rehoused-without-the-means-to-stay) looks at people rehoused into homes they cannot pay for.

### What sets the rates

The rates are not given: they come from the decisions of employers, owners, households and the state.

**Jobs and money.** Households lose their job at rate $s$ and find one at rate $f$. An unemployed household receives a benefit $\beta$ and a housing aid $a$, and needs $c$ for everything except housing. So it can pay a rent $R$ if and only if

\begin{equation}
c + R \le \beta + a. \label{eq:canpay}
\end{equation}

A household that loses its job falls into arrears when $\eqref{eq:canpay}$ fails, unless the state **guarantees rents**, that is, pays the rent when the tenant cannot. So $s_A = s$ when $\eqref{eq:canpay}$ fails and there is no guarantee, and $s_A = 0$ otherwise.

**Owners.** The owner of an empty dwelling rents it to an applicant only if the expected gain is at least the value $V - t$ of keeping it empty, where $V$ is what an empty dwelling is worth to its owner (to move into, to lend, to sell free of tenants) and $t$ is a tax on empty dwellings. The expected gain depends on the risk $d$ that the applicant does not pay and on the owner's loss $L$ when that happens; it is computed [below](#why-owners-refuse-tenants). An applicant without a job does not pay ($d = 1$) if $\eqref{eq:canpay}$ fails, and pays ($d = 0$) otherwise. An applicant with a job may lose it later: their risk is some $d \ge 0$ if $\eqref{eq:canpay}$ fails, and $0$ otherwise. With a guarantee, the owner is paid whatever happens.

**Leaving the street.** People in the street find a job at rate $f_S$; once they have one, they find a dwelling at once if owners accept applicants with a job. If owners accept applicants without a job, people in the street find a dwelling at rate $\mu$ without waiting for a job. And the state may rehouse them itself, at rate $r_P$. So

$$
r = f_S\,\mathbf{1}_E + \mu\,\mathbf{1}_U + r_P,
$$

where $\mathbf{1}_E$ is $1$ if owners accept applicants with a job and $0$ otherwise, and $\mathbf{1}_U$ is the same for applicants without a job.

**Dwellings.** There are $k$ dwellings per household. Households who own a dwelling may keep a spare one empty, as insurance against losing their own home, and they keep more when they see more people in the street: $h(m)$ dwellings per household are kept empty when a share $m$ of households is in the street, with $h$ increasing. The households with a home cannot outnumber the dwellings left to live in:

$$
1 - m \le k - h(m).
$$

**The state** chooses the benefit $\beta$, the aid $a$, the guarantee, the tax $t$, the rate $r_P$ of public rehousing, and the care that lowers the death rate $p$. It pays for them with taxes.

| Parameter | Meaning | Set by |
|---|---|---|
| $s$, $f$ | rates of losing and of finding a job | employers |
| $\sigma$ | rate of losing one's home for other reasons | life |
| $\beta$, $a$ | unemployment benefit, housing aid | the state |
| $c$ | cost of subsistence, housing excluded | prices |
| $R$ | rent | the market |
| $e$ | rate at which households in arrears are evicted | the law |
| $V$ | value of an empty dwelling to its owner | owners |
| $t$ | tax on empty dwellings | the state |
| $L$ | owner's loss when a tenant does not pay | the law |
| $d$ | risk that an applicant with a job stops paying | employers |
| guarantee | the state pays the rent that a tenant cannot | the state |
| $f_S$ | rate of finding a job, from the street | employers |
| $\mu$ | rate of finding a dwelling, for an applicant owners accept | the market |
| $r_P$ | rate of public rehousing | the state |
| $p$ | death rate in the street | care |
| $k$ | dwellings per household | building |
| $h(m)$ | dwellings per household kept empty as insurance | households |

### Equilibrium

If dwellings were never short, the flows would settle at a share $m_0$ of households in the street, computed in the [next section](#the-flow-term). When dwellings are short, every dwelling left to live in is occupied, and the share in the street is $1 - k + h(m)$, which is then the larger of the two. So an **equilibrium** is a share $m$ with

\begin{equation}
m = \max\bigl(m_0,\ 1 - k + h(m)\bigr). \label{eq:equilibrium}
\end{equation}

The deaths in the street, per household and per unit of time, are then $D = p\,m$.

## The flow term

!!! abstract "Theorem"

    Assume that the rates are non-negative, $f > 0$ and $r + p > 0$. The flows balance for exactly one division of the households between the three states. In it:

    1. a share

        $$
        u = \frac{s_A}{s_A + f + \sigma + e}
        $$

        of the households with a home are in arrears;
    2. households with a home lose it at the rate $b = \sigma + e\,u$;
    3. the share in the street is

        $$
        m_0 = \frac{b}{b + r + p}, \qquad\text{that is,}\qquad \frac{m_0}{1 - m_0} = b \cdot \frac{1}{r + p}.
        $$

    Lean: [`steady_state`, `steady_state_exists`, `streetShare_odds`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Flows.lean).

??? note "Proof"

    Let $P$, $A$ and $m$ be the shares of households that pay, are in arrears and are in the street, so that $P + A + m = 1$. In arrears and in the street, the inflow equals the outflow:

    $$
    (f + \sigma + e)\,A = s_A\,P, \qquad \sigma P + (\sigma + e)\,A = (r + p)\,m.
    $$

    The paying state then balances too, since every flow out of one state goes into another. Write $K = s_A + f + \sigma + e > 0$. Adding $s_A A$ to both sides of the first equation gives $K A = s_A (P + A) = s_A (1 - m)$, so $A = u\,(1 - m)$: this is point 1, since $1 - m$ is the share with a home.

    Replacing $P$ by $1 - m - A$ in the second equation gives $\sigma (1 - m) + e A = (r + p)\, m$, that is, $(\sigma + e u)(1 - m) = (r + p)\, m$, or $b\,(1 - m) = (r + p)\, m$. Since $b \ge 0$ and $r + p > 0$, solving for $m$ gives point 3.

    Conversely, these values of $A$ and $m$, with $P = (1 - u)(1 - m)$, satisfy both equations. $\blacksquare$

The odds of being in the street are a product of two factors. By the [mean waiting time](../foundations/probability.md#waiting-time), a person in the street leaves it after $T = 1 / (r + p)$ on average, so

$$
\frac{m_0}{1 - m_0} = b \times T:
$$

how often households lose their home, times how long they stay in the street. Each mechanism of this page acts on one of the factors $b$ and $T$, or on the stock term of $\eqref{eq:equilibrium}$:

- **$b$**: the labour market ($s$, $f$), the benefit, the aid and the rent through $\eqref{eq:canpay}$, the guarantee, evictions ($e$), everything else ($\sigma$);
- **$T$**: owners ($V$, $t$, $L$, $d$, the guarantee), jobs found from the street ($f_S$), the state ($r_P$), death ($p$);
- **the stock term**: the number of dwellings ($k$) and the ones kept empty ($h$).

The aim often summed up as "rare, brief and non-recurring" is a small $b$, a small $T$, and, as a [section below](#rehoused-without-the-means-to-stay) shows, people who stay housed once rehoused.

## What is forced

!!! abstract "Theorem"

    Assume that the rates are non-negative, $f > 0$ and $r + p > 0$.

    1. $b > 0$ if and only if $\sigma > 0$, or $s_A > 0$ and $e > 0$.
    2. $m_0 > 0$ if and only if $b > 0$.
    3. In every equilibrium, $m \ge m_0$ and $m \ge 1 - k$.

    Lean: [`lossRate_pos_iff`, `streetShare_pos_iff`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Flows.lean), [`Economy.flow_le`, `Economy.counting`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Economy.lean).

??? note "Proof"

    1. We have $b = \sigma + e\,u$ with $u \ge 0$. If $\sigma > 0$, then $b \ge \sigma > 0$. If $s_A > 0$ and $e > 0$, then $u > 0$ and $e\,u > 0$. Conversely, if $\sigma = 0$ and $s_A = 0$, then $u = 0$ and $b = 0$; if $\sigma = 0$ and $e = 0$, then $b = 0$.
    2. The denominator $b + r + p$ is positive.
    3. By $\eqref{eq:equilibrium}$, $m$ is at least each of the two terms, and $1 - k + h(m) \ge 1 - k$ since $h(m) \ge 0$. $\blacksquare$

So there are three ways to have people in the street: homes lost for other reasons ($\sigma > 0$), arrears that end in eviction ($s_A > 0$ and $e > 0$), or too few dwellings. The first is forced by life itself. The next sections look at the others, parameter by parameter.

### Some unemployment is unavoidable

When nobody ever loses their home ($\sigma = e = 0$) and the unemployed cannot pay their rent ($s_A = s$), the share in arrears of point 1 of the [previous theorem](#the-flow-term) is the share of households without a job.

!!! abstract "Theorem"

    With $\sigma = e = 0$ and $s_A = s$, the share in arrears is $u = \dfrac{s}{s + f}$. If $s > 0$ and $f \ge 0$, it is positive. It can be made as small as we like by raising $f$, but it is never zero.

    Lean: [`arrearsShare_unemployment`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Flows.lean), [`unemployment_pos`, `unemployment_small`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Unemployment.lean).

??? note "Proof"

    The formula is point 1 of the previous theorem with $\sigma = e = 0$. It is positive since $s > 0$ and $s + f > 0$.

    Given $\varepsilon > 0$, take $f = s / \varepsilon$. Then

    $$
    u = \frac{s}{s + s/\varepsilon} = \frac{\varepsilon}{\varepsilon + 1} < \varepsilon. \qquad \blacksquare
    $$

Everything that makes finding a job slow, such as hiring costs, training that does not match the jobs on offer, or many people retraining for the same jobs at once, keeps $f$ finite. So **someone is always between jobs**. By point 1 of the theorem on [what is forced](#what-is-forced), this puts people in the street only if $s_A > 0$ and $e > 0$: if the unemployed cannot pay, and are evicted.

## Losing one's home

### From a lost job to the street

!!! abstract "Theorem"

    Assume that the rates are non-negative and $s_A + f + \sigma > 0$.

    1. The rate $b = \sigma + \dfrac{e\, s_A}{s_A + f + \sigma + e}$ increases with $e$ and with $s_A$, and decreases with $f$.
    2. If nobody falls into arrears ($s_A = 0$), then $b = \sigma$, whatever $s$ and $f$. This is the case when the unemployed can pay their rent, or when the state guarantees rents.

    Lean: [`lossRate_mono_e`, `lossRate_mono_sA`, `lossRate_anti_f`, `lossRate_no_arrears`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Flows.lean), [`Economy.b_of_covered`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Economy.lean).

??? note "Proof"

    1. Write $C = s_A + f + \sigma > 0$. If $e \le e'$, then $\dfrac{e}{C + e} \le \dfrac{e'}{C + e'}$, since multiplying out gives $e\,C \le e'\,C$; multiplying by $s_A \ge 0$ shows that $b$ increases with $e$. In the same way, $\dfrac{s_A}{s_A + f + \sigma + e}$ increases with $s_A$, and it decreases with $f$, which only appears in the denominator.
    2. If $s_A = 0$, the fraction is $0$. By the definition of $s_A$, this happens when $\eqref{eq:canpay}$ holds or when there is a guarantee. $\blacksquare$

A household in arrears leaves this state by finding a job, by being evicted, or by losing its home for another reason. The flows out of arrears are $f A$, $e A$ and $\sigma A$, so a fraction $e / (f + \sigma + e)$ of the households that leave arrears are evicted. Unemployment turns into homelessness only through arrears, and there are no arrears when the unemployed can pay their rent.

Point 2 answers a common objection to a benefit that covers the rent: that people would then look for work less hard. In the model, a smaller $f$ means more unemployment and a higher cost for the benefit, but not one more household losing its home.

### The resources exist

!!! abstract "Theorem"

    If the total output $Y$ is at least $N(c + R)$, where $N$ is the number of households, there is a way to share it that gives each household at least $c + R$.

    Lean: [`floor_feasible`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Feasibility.lean).

??? note "Proof"

    Give each household $Y / N$. The total is $Y$, and $Y / N \ge c + R$ because $Y \ge N(c + R)$. $\blacksquare$

The proof is trivial, and that is the point. Frictions, risks and disasters make the economy smaller or more uncertain, but as long as output exceeds subsistence and rent for everyone, a benefit that satisfies $\eqref{eq:canpay}$ is possible: **no impossibility comes from the amounts**. If the unemployed cannot pay their rent, it comes from how output is distributed.

### Who receives a housing benefit?

The housing aid $a$ is paid to tenants, so they pay $R - a$ when the rent is $R$. Take a demand for dwellings that decreases with what tenants pay, $\kappa_1 - \delta\,(R - a)$ with $\delta > 0$, and a supply that increases with the rent, $\kappa_2 + \eta\,R$ with $\eta \ge 0$. The coefficient $\eta$ measures how fast new dwellings appear when rents rise.

!!! abstract "Theorem"

    1. The rent at which demand equals supply is

        $$
        R(a) = \frac{\kappa_1 - \kappa_2 + \delta\, a}{\delta + \eta},
        $$

        and the aid raises it by

        $$
        R(a) - R(0) = \frac{\delta}{\delta + \eta}\, a.
        $$

        The fraction $\frac{\delta}{\delta + \eta}$ of the aid goes to the owners. If the number of dwellings cannot change ($\eta = 0$), the rent rises by the **whole** aid.
    2. The gap $c + R(a) - \beta - a$ between what an unemployed tenant needs and what they have narrows by only $\frac{\eta}{\delta + \eta}\, a$. If $\eta = 0$, it does not narrow at all.

    Lean: [`eqRent_clears`, `eqRent_unique`, `rent_rise`, `owners_share_mem`, `rent_rise_fixed_supply`, `gap_with_aid`, `gap_fixed_supply`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Incidence.lean).

??? note "Proof"

    1. The equation $\kappa_1 - \delta\,(R - a) = \kappa_2 + \eta\,R$ is linear in $R$: it is $(\delta + \eta)\,R = \kappa_1 - \kappa_2 + \delta\,a$, whose only solution is $R(a)$ since $\delta + \eta > 0$. Subtracting $R(0)$ gives the rise. If $\eta = 0$, the fraction is $\delta / \delta = 1$.
    2. By point 1, $c + R(a) - \beta - a = c + R(0) - \beta - \bigl(1 - \frac{\delta}{\delta + \eta}\bigr)\, a$, and $1 - \frac{\delta}{\delta + \eta} = \frac{\eta}{\delta + \eta}$. $\blacksquare$

An aid paid to all tenants raises rents, and the more so the harder it is to build. When building is impossible, it leaves $\eqref{eq:canpay}$ exactly as it was, so it changes neither $s_A$ nor the refusal of applicants without a job, and the whole aid goes to the owners. This does not make aids useless: it is the comparison between $\delta$ and $\eta$ that decides who benefits. It is also a reason why the state sometimes prefers to guarantee rents, or to **own** dwellings, whose rent it sets itself.

## Leaving the street

### Why owners refuse tenants

The owner of a dwelling can rent it at a rent $R$ to a tenant who fails to pay with probability $d$. When that happens, the owner loses $L$: unpaid rent, the cost and delay of an eviction, repairs. The expected gain from renting is

$$
g(d) = R\,(1 - d) - d\,L = R - d\,(R + L).
$$

Upkeep and taxes on the dwelling are paid whether it is rented or not, so they do not enter the comparison. The owner rents only if $g(d)$ is at least the value $\theta$ of the best other use of the dwelling, which is $\theta = V - t$ when that use is keeping it empty:

\begin{equation}
\theta \le R - d\,(R + L). \label{eq:accept}
\end{equation}

The risk $d$ depends on the tenant: write $d(y)$ for a tenant with income $y$, and assume that it does not increase with income. In the model, it falls from $1$ to $0$ when the income becomes large enough for $\eqref{eq:canpay}$.

!!! abstract "Theorem"

    Assume $R + L \ge 0$.

    1. **Income threshold.** If an owner accepts a tenant with income $y$, they accept every tenant with income $y' \ge y$. So the accepted incomes are all those above some threshold.
    2. **Protection and selection.** If the loss on default $L$ increases, every tenant refused before is still refused.
    3. **Guarantee.** If a guarantor pays the rent when the tenant defaults, the gain is $R$ whatever the tenant's risk.

    Lean: [`accepts_of_le_income`, `accepts_of_le_loss`, `rentGain_guaranteed`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Screening.lean).

??? note "Proof"

    1. If $y \le y'$, then $d(y') \le d(y)$, so $R - d(y')(R + L) \ge R - d(y)(R + L) \ge \theta$, using $R + L \ge 0$.
    2. In $R(1 - d) - d\,L$, the term $-d\,L$ decreases when $L$ increases, since $d \ge 0$. So the gain can only fall, and $\eqref{eq:accept}$ that failed still fails.
    3. With a guarantee, the owner receives $R$ in both cases, which amounts to a loss $L = -R$: $g(d) = R - d(R - R) = R$. $\blacksquare$

The first point shows that refusing poor tenants needs no ill will: an owner who simply compares two numbers turns away everyone below an income threshold. An applicant who will not pay at all ($d = 1$) brings $g(1) = -L$, so they are refused as soon as $V - t + L > 0$, that is, as soon as renting to them is worse for the owner than keeping the dwelling empty. In the model, this is the case of every applicant without a job when $\eqref{eq:canpay}$ fails, which closes the route $\mu$ out of the street. The third point shows what reopens it: someone else carrying the risk.

### Why lower rents do not help

If there are more dwellings than households, why do rents not fall until everyone can pay? Because no owner rents for less than $V - t$, the value of keeping the dwelling empty.

!!! abstract "Theorem"

    1. If $\beta + a - c < V - t$, then at every rent $R \ge V - t$, the unemployed cannot pay: $c + R > \beta + a$.
    2. A tax on empty dwellings $t \ge V - (\beta + a - c)$ makes some rent acceptable to owners and payable by the unemployed.

    Lean: [`no_rent_clears`, `affordable_with_tax`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Screening.lean), [`Economy.not_canPay`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Economy.lean).

??? note "Proof"

    1. $R \ge V - t > \beta + a - c$.
    2. The rent $R = \beta + a - c$ satisfies $c + R \le \beta + a$, and $R \ge V - t$ because $t \ge V - R$. $\blacksquare$

Competition between owners can push rents down to $V - t$, not below. When what the poorest can pay, $\beta + a - c$, is below that, no rent clears the market for them, however many dwellings are empty. The gap can be closed from either side: by raising what the poorest can pay, or by taxing empty dwellings.

### Why dwellings stay empty

!!! abstract "Theorem"

    1. **A surplus is not enough.** A person refused by the owner of every dwelling has no home in any allocation that respects the owners' choices, however many dwellings there are.
    2. For every number $H$ of dwellings, there is such a market with **one** person and $H$ dwellings in which that person has no home.
    3. **Vacancy tax.** A tax $t \ge V - g(d)$ makes the owner prefer renting to the tenant.

    Lean: [`refused_unhoused`, `surplus_example`, `accepts_with_tax`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Screening.lean).

??? note "Proof"

    1. If the person were housed, they would live in some dwelling whose owner accepts them, which contradicts the assumption.
    2. Take every owner with $V = 1$, $t = 0$, and a person who never pays ($d = 1$), with $R = 1$ and $L = 0$. The gain is $1 \cdot 0 - 1 \cdot 0 = 0 < 1$: every owner refuses. Apply point 1.
    3. If $t \ge V - g(d)$, then $V - t \le g(d)$, which is $\eqref{eq:accept}$ with $\theta = V - t$. $\blacksquare$

This explains why empty dwellings and people without a home can coexist in the same place. It also shows which taxes matter. A tax on property in general is paid whether the dwelling is rented or empty, so it cancels from the comparison and **does not push** owners to rent. Only a tax that falls on empty dwellings changes the decision.

### Protecting tenants cuts both ways

Rules that protect tenants, such as slow evictions, lower $e$. This has two effects. It lowers $b$, by the theorem on [lost jobs](#from-a-lost-job-to-the-street): fewer households in arrears are evicted before they find a job. But it raises the owner's loss on a default: if an eviction takes $1/e$ on average and the tenant pays nothing meanwhile, the owner loses the rent for that time on top of fixed costs $L_0$, so

$$
L = L_0 + \frac{R}{e}.
$$

By point 2 of the theorem on [refusing tenants](#why-owners-refuse-tenants), owners then become more selective, and they may refuse even applicants with a job. Take a market without a guarantee or public rehousing, where the unemployed cannot pay, so that people leave the street at rate $f_S$ if owners accept applicants with a job, and $0$ otherwise.

!!! abstract "Theorem"

    1. If $e > 0$ and $\theta < R - d(R + L_0)$, owners accept an applicant with risk $d$ if and only if

        $$
        e \ge \frac{d\,R}{R - d\,(R + L_0) - \theta}.
        $$

    2. As long as owners keep accepting applicants with a job, slowing evictions lowers the share in the street $m_0$.
    3. If owners accept applicants with a job when the rate of losing one's home is $b_1$, with fast evictions, but not when it is $b_2$, with slow evictions, then slowing evictions raises $m_0$ if and only if

        $$
        (b_1 - b_2)\, p < b_2\, f_S.
        $$

    Lean: [`accepts_iff_fast`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Screening.lean), [`protection_helps`, `protection_backfires_iff`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Protection.lean).

??? note "Proof"

    1. With $L = L_0 + R/e$, the gain is $R - d(R + L_0) - d R / e$, so $\eqref{eq:accept}$ is $d R / e \le R - d(R + L_0) - \theta$. Since $e > 0$, this is $d R \le e\,\bigl(R - d(R + L_0) - \theta\bigr)$, and since the factor of $e$ is positive, it is the inequality of point 1.
    2. Slower evictions lower $b$ by the theorem on [lost jobs](#from-a-lost-job-to-the-street), and $m_0 = b / (b + f_S + p)$ increases with $b$: multiplying out, $\frac{b}{b + C} \le \frac{b'}{b' + C}$ is $b\,C \le b'\,C$ for $C = f_S + p > 0$.
    3. The shares are $m_0 = \frac{b_1}{b_1 + f_S + p}$ before and $m_0 = \frac{b_2}{b_2 + p}$ after. Multiplying out, the first is smaller if and only if $b_1 (b_2 + p) < b_2 (b_1 + f_S + p)$, that is, $b_1 p < b_2 f_S + b_2 p$. $\blacksquare$

For example, count time in years. Suppose a fiftieth of paying households fall into arrears each year ($s_A = 1/50$), a job takes about a year to find ($f = 49/50$, $f_S = 1$), $\sigma = 0$, and a tenth of the people in the street die each year ($p = 1/10$). Slowing evictions from one year ($e = 1$) to four ($e = 1/4$) lowers $b$ from $1/100$ to $1/250$. If owners then stop accepting applicants from the street, the share in the street rises from $1/111$, under $1\%$, to $1/26$, almost $4\%$.

Lean: [`protection_example`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Protection.lean).

Protection keeps people in their homes and keeps others out. A guarantee does better than any speed of eviction: it removes arrears ($s_A = 0$, so $b = \sigma$, the smallest possible value) and, at a rent of at least $V - t$, makes every applicant acceptable, which can only raise $r$.

### Deaths and care

The deaths in the street, per household and per unit of time, are $D = p\,m$. When dwellings are not short, $m = m_0$ and

$$
D = \frac{p\,b}{b + r + p}.
$$

!!! abstract "Theorem"

    With $b, r, p \ge 0$ and $r + p > 0$:

    1. $D > 0$ if and only if $b > 0$ and $p > 0$;
    2. $D$ decreases when $r$ increases;
    3. for every $\varepsilon > 0$ there is a rate $r$ with $D < \varepsilon$;
    4. **care**: lowering $p$ lowers $D$, but raises $m_0$.

    Lean: [`deaths_pos_iff`, `deaths_antitone_r`, `deaths_small`, `care_lowers_deaths`, `care_raises_count`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Street.lean).

??? note "Proof"

    1. $D$ is the product of $p$ and $m_0$, and $m_0 > 0$ if and only if $b > 0$ by the theorem on [what is forced](#what-is-forced).
    2. The numerator $p\,b$ does not depend on $r$, and the denominator grows with $r$.
    3. Take $r = b\,(p + 1) / \varepsilon$. If $b = 0$, then $D = 0$. Otherwise $m_0 < b / r = \varepsilon / (p + 1)$, since $b + r + p > r$, so $D = p\, m_0 \le p\, \varepsilon / (p + 1) < \varepsilon$.
    4. $m_0 = b / (b + r + p)$ decreases when $p$ increases. For $D$, if $p \le p'$, multiplying out $\frac{p\,b}{b + r + p} \le \frac{p'\,b}{b + r + p'}$ gives $p\,b\,(b + r) \le p'\,b\,(b + r)$, which holds since $b\,(b + r) \ge 0$. $\blacksquare$

So deaths in the street are positive exactly when people keep losing their home and the street kills. Prevention lowers $b$, rehousing raises $r$, care lowers $p$. Point 4 is a warning about counts: people leave the street by dying, so care that keeps them alive **raises** the number of people in the street. A count that falls is not always good news.

### Who stays in the street

Being in the street damages health, papers get lost, addictions start or get worse, and each of these makes it harder to leave. Suppose that people who arrive in the street are first in a *recent* stage, which they leave at rate $\ell_1$ (rehoused or dead) or by becoming *chronic*, at rate $\chi$. Chronic people leave the street at a rate $\ell_2$. With $m_1$ and $m_2$ the shares of households in each stage, the flows balance when

$$
b\,(1 - m_1 - m_2) = (\ell_1 + \chi)\, m_1, \qquad \chi\, m_1 = \ell_2\, m_2.
$$

!!! abstract "Theorem"

    Assume that the rates are non-negative, $\ell_1 + \chi > 0$, $\ell_2 > 0$ and $m_1 > 0$.

    1. With $m = m_1 + m_2$, we still have $m = b\,(1 - m)\, T$, where

        $$
        T = \frac{1}{\ell_1 + \chi} + \frac{\chi}{(\ell_1 + \chi)\,\ell_2}.
        $$

    2. Of the people who leave the recent stage, a fraction $\dfrac{\chi}{\ell_1 + \chi}$ become chronic.
    3. Of the people in the street at a given moment, a fraction $\dfrac{\chi}{\chi + \ell_2}$ are chronic.
    4. If $\chi > 0$ and $\ell_2 < \ell_1$, the fraction in point 3 is larger than the fraction in point 2.

    Lean: [`chronic_odds`, `chronic_entry_share`, `chronic_stock_share`, `chronic_overrepresented`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Flows.lean).

??? note "Proof"

    1. By the second equation, $m_2 = \chi\, m_1 / \ell_2$, so $m = m_1 \bigl(1 + \frac{\chi}{\ell_2}\bigr)$, and by the first, $m_1 = \frac{b\,(1 - m)}{\ell_1 + \chi}$. Together, $m = b\,(1 - m) \cdot \frac{1}{\ell_1 + \chi}\bigl(1 + \frac{\chi}{\ell_2}\bigr) = b\,(1 - m)\, T$.
    2. The flows out of the recent stage are $\ell_1 m_1$ and $\chi\, m_1$.
    3. $\dfrac{m_2}{m_1 + m_2} = \dfrac{\chi\, m_1 / \ell_2}{m_1 (1 + \chi / \ell_2)} = \dfrac{\chi}{\ell_2 + \chi}$.
    4. Both fractions have the numerator $\chi > 0$, and the denominator $\chi + \ell_2$ is smaller than $\ell_1 + \chi$. $\blacksquare$

$T$ is again the mean time spent in the street: $\frac{1}{\ell_1 + \chi}$ in the recent stage, plus $\frac{1}{\ell_2}$ in the chronic stage for the fraction $\frac{\chi}{\ell_1 + \chi}$ who reach it. For example, with time in years, take $\chi = 1/10$, $\ell_1 = 9/10$ and $\ell_2 = 1/50$. Only $1/10$ of the people who arrive in the street become chronic, but they are $5/6$ of the people in the street at any given moment.

Lean: [`chronic_example`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Flows.lean).

Most people who lose their home leave the street quickly, yet a count on a given night finds mostly people who have been there for years. Both are true at once, and policies aimed at either group look very different: raising $\ell_1$ (rehousing quickly) keeps people from becoming chronic, raising $\ell_2$ helps those who already are.

### Offers that are refused

Some people refuse the help offered to them. Suppose that the state makes offers of housing at a rate $o$, each accepted with probability $\alpha$, so that the rate of leaving the street is $r_0 + \alpha\, o$, where $r_0$ covers all the other ways out.

!!! abstract "Theorem"

    Let $b, r_0, p \ge 0$.

    1. If $\alpha > 0$, then for every $\varepsilon > 0$ there is a rate of offers $o$ with $m_0 < \varepsilon$.
    2. If $\alpha = 0$, the rate of offers has no effect on $m_0$.

    Lean: [`offers_small`, `offers_refused`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Flows.lean).

??? note "Proof"

    1. The share $m_0 = \frac{b}{b + r_0 + \alpha\, o + p}$ is the share $\frac{b}{b + r + p'}$ with $r = \alpha\, o$ and $p' = r_0 + p$. Take $r = b / \varepsilon$, that is, $o = b / (\alpha\, \varepsilon)$: if $b = 0$, then $m_0 = 0$; otherwise $m_0 < \frac{b}{r} = \varepsilon$.
    2. $\alpha\, o = 0$ for every $o$. $\blacksquare$

So refusals do not put a floor under homelessness unless someone refuses **every** offer. And $\alpha$ is a property of the offer as much as of the person: a place in a dormitory that separates couples, excludes pets or requires sobriety is refused far more often than a flat with no conditions, the approach known as "Housing First".

### Rehoused without the means to stay

Until now, everyone who leaves the street starts again as a paying household. Suppose instead that people leave it at a rate $x$ into a home they can pay for, and at a rate $y$ into a home they cannot pay for, so that they start in arrears: for instance a temporary aid that stops, or a rent above what they have.

!!! abstract "Theorem"

    Assume that the rates are non-negative, $s_A + f + \sigma > 0$ and $x + y > 0$. With $K = s_A + f + \sigma + e$:

    1. The share in the street is

        $$
        m_0 = \frac{\sigma K + e\, s_A}{\sigma K + e\, s_A + x\,K + y\,(s_A + f + \sigma)},
        $$

        which is the share of the [flow term](#the-flow-term) when $y = 0$.
    2. **Recurrence.** At the same total rate $x + y$, rehousing more people into homes they cannot pay for raises $m_0$.

    Lean: [`steady_state_gen`, `streetShareGen_zero`, `recurrence`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Flows.lean).

??? note "Proof"

    1. The balance equations become $(f + \sigma + e)\,A = s_A P + y\, m$ and $\sigma P + (\sigma + e)\,A = (x + y)\,m$. As in the proof of the [flow term](#the-flow-term), the first gives $K A = s_A (1 - m) + y\, m$, and the second $\sigma (1 - m) + e A = (x + y)\, m$. Multiplying the second by $K$ and replacing $K A$:

        $$
        (1 - m)(\sigma K + e\, s_A) + e\, y\, m = (x + y)\, K\, m,
        $$

        which gives the formula, since $(x + y) K - e\, y = x K + y\,(s_A + f + \sigma)$. With $y = 0$, divide the numerator and the denominator by $K$.
    2. The numerator does not change. If $x + y = x' + y'$ and $y \le y'$, the denominators differ by $(x - x') K + (y - y')(K - e) = (y' - y)\, e \ge 0$: the one with more people rehoused into arrears is smaller. $\blacksquare$

A home that the household cannot pay for is a stay of execution: it starts in arrears and is evicted at rate $e$ unless it finds a job first. "Non-recurring" requires rehousing with the means to stay.

## Enough dwellings

### A counting bound

The stock term of $\eqref{eq:equilibrium}$ is a matter of counting. Count a household as one "person". An **allocation** houses some of the people, each in a dwelling of their own.

!!! abstract "Theorem"

    1. With $N$ people and $H$ dwellings, every allocation leaves at least $N - H$ people without a home.
    2. **Local shortages.** If nobody moves between regions, and region $j$ has $N_j$ people and $H_j$ dwellings, every allocation leaves at least $\sum_j \max(0, N_j - H_j)$ people without a home. This is at least $\max(0, N - H)$, and it can be positive when there are more dwellings than people.

    Lean: [`unhoused_ge`, `regional_shortage`, `regional_example`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Scarcity.lean).

??? note "Proof"

    1. No two housed people share a dwelling, so there are at most $H$ housed people. The others, at least $N - H$ of them, have no home.
    2. Apply point 1 in each region. Each term $\max(0, N_j - H_j)$ is at least $0$ and at least $N_j - H_j$, so the sum is at least $0$ and at least $\sum_j (N_j - H_j) = N - H$. For an example, take two regions of $100$ people, with $80$ and $150$ dwellings: there are $230$ dwellings for $200$ people, but at least $20$ people have no home. $\blacksquare$

In the model, $k = H / N$, and point 1 is the bound $m \ge 1 - k$ of the theorem on [what is forced](#what-is-forced). When $k < 1$, homelessness is forced by counting alone. Point 2 shows that a national surplus does not prevent local shortages, when the jobs are in one place and the empty dwellings in another. The next section shows that even in one place, a surplus is not enough.

### Spare units as insurance

Someone who has lost their home once, or who sees many people lose theirs, has a reason to keep a spare dwelling empty, ready to move into: it is an insurance. But every spare dwelling is one fewer for others. More people in the street makes owners keep more spare dwellings, which leaves even more people in the street. This is why $h$ increases with $m$, and why $\eqref{eq:equilibrium}$ defines $m$ only implicitly: the equilibria are the fixed points of the map

$$
\Gamma(m) = \max\bigl(m_0,\ 1 - k + h(m)\bigr),
$$

which is **increasing**. Assume $0 \le h(m) \le k$, so that $\Gamma$ maps $[0, 1]$ to itself.

!!! abstract "Theorem"

    1. There is a least equilibrium $m_-$ and a greatest equilibrium $m_+$.
    2. Starting at or above $m_+$, the share in the street never falls below $m_+$. Starting at or below $m_-$, it never rises above $m_-$.
    3. If the spare dwellings $h$ decrease, $m_-$ and $m_+$ can only decrease.
    4. If $h(m) \le k - 1$ for every $m$, the only equilibrium is $m_0$.

    Lean: [`Economy.equilibria_exist`, `Economy.ΓI_le`, `Economy.unique_of_surplus`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Economy.lean), [`iterate_le_lfp`, `gfp_le_iterate`, `lfp_le_lfp`, `gfp_le_gfp`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Hoarding.lean).

??? note "Proof"

    $\Gamma$ is increasing because $h$ is, and $0 \le m_0 \le \Gamma(m) \le \max(m_0, 1) = 1$ because $h(m) \le k$.

    1. This is the [Knaster–Tarski theorem](../foundations/order.md#knaster-tarski) applied to $\Gamma$.
    2. This is the theorem on [staying on one side of a fixed point](../foundations/order.md#stay-above).
    3. Lowering $h$ lowers $\Gamma$ at every point; apply the theorem on [comparing the fixed points of two maps](../foundations/order.md#compare).
    4. Then $1 - k + h(m) \le 0 \le m_0$, so $\Gamma(m) = m_0$ for every $m$. $\blacksquare$

When $m_- < m_+$, the same economy, with the same people and the same dwellings, has a good and a bad equilibrium, and **which one it is in depends on its history**. An example shows that this happens with a surplus of dwellings.

#### An example

Take $k = 1.1$ dwellings per household, a surplus of $10\%$. Owners keep empty, as insurance, spare dwellings amounting to $2m$ (twice the share of households they see in the street), up to $0.4$. Then $h(m) = \min(2m, 0.4)$ and

$$
\Gamma(m) = \max\bigl(m_0,\ \min(2m, 0.4) - 0.1\bigr).
$$

!!! abstract "Theorem"

    Assume $0 \le m_0 \le 0.1$.

    1. $\Gamma$ is increasing, and $\Gamma(m) \le 0.3$.
    2. The equilibria are $m = m_0$, $m = 0.1$ and $m = 0.3$.
    3. If $m_0 < m < 0.1$, then $\Gamma(m) < m$: homelessness shrinks back towards $m_0$.
    4. If $0.1 < m < 0.3$, then $m < \Gamma(m) \le 0.3$: homelessness grows, without passing $0.3$.

    Lean: [`Economy.Γ_example`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Economy.lean), [`G_mono`, `G_le`, `G_fixed_iff`, `G_lt_of_small`, `lt_G_of_middle`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Hoarding.lean).

??? note "Proof"

    1. $\min(2m, 0.4)$ is increasing in $m$, and so is the maximum with $m_0$. Both $m_0$ and $\min(2m, 0.4) - 0.1$ are at most $0.3$.
    2. If $\Gamma(m) = m_0$, then $m = m_0$, and conversely $m_0$ is an equilibrium since $\min(2m_0, 0.4) - 0.1 \le 2 m_0 - 0.1 \le m_0$. Otherwise $m = \min(2m, 0.4) - 0.1$: if $2m \le 0.4$, this gives $m = 2m - 0.1$, so $m = 0.1$; if $2m \ge 0.4$, it gives $m = 0.3$. Conversely, $\Gamma(0.1) = \max(m_0, 0.1) = 0.1$ and $\Gamma(0.3) = \max(m_0, 0.3) = 0.3$.
    3. For $m_0 < m < 0.1$: $\min(2m, 0.4) - 0.1 \le 2m - 0.1 < m$, and $m_0 < m$, so $\Gamma(m) < m$.
    4. For $0.1 < m \le 0.2$: $\Gamma(m) \ge 2m - 0.1 > m$. For $0.2 \le m < 0.3$: $\Gamma(m) \ge 0.3 > m$. The bound $\Gamma(m) \le 0.3$ is point 1. $\blacksquare$

The middle equilibrium $0.1$ is a tipping point. Below it, the economy returns towards the flow term $m_0$. A shock that pushes $m$ above it, such as an economic crisis or a natural disaster, sends the economy up towards $30\%$, and by point 2 of the previous theorem it stays at or above $0.3$ once there, **even after the shock is over**. This happens with $10\%$ more dwellings than households: every owner keeps spare dwellings rationally, and together they create the shortage they are insuring against. Bank runs have the same structure.

### Pooled insurance needs far fewer units

Self-insurance is costly: if each of $N$ households keeps a spare dwelling, that is $N$ dwellings. A common reserve only has to cover the households that actually lose their home at the same time.

Assume each household loses its home with probability $q$ during the time a reserve dwelling stays occupied, independently of the others. The number $X$ who do has mean $Nq$ and standard deviation $\sqrt{Nq(1 - q)}$ ([admitted](../foundations/probability.md#binomial)). By [Chebyshev's inequality](../foundations/probability.md#chebyshev), $X$ exceeds $Nq + z\sqrt{Nq(1 - q)}$ with probability at most $1/z^2$. So a reserve of

$$
\rho = Nq + z\sqrt{Nq(1 - q)}
$$

dwellings is enough, except with probability at most $1/z^2$.

!!! abstract "Theorem"

    Let $0 \le q \le 1$ and $z \ge 0$.

    1. If $z^2 q \le N(1 - q)$, then $\rho \le N$: the reserve is no larger than self-insurance.
    2. Per household, the reserve is

        $$
        \frac{\rho}{N} = q + z\sqrt{\frac{q(1 - q)}{N}},
        $$

        which tends to $q$ as $N$ grows.

    Lean: [`reserve_le`, `reserve_div`, `reserve_per_household`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Pooling.lean).

??? note "Proof"

    1. It is enough that $z\sqrt{Nq(1 - q)} \le N(1 - q)$. Both sides are $\ge 0$, so it is enough to compare their squares: $z^2 N q (1 - q) \le N^2 (1 - q)^2$. This follows from multiplying $z^2 q \le N(1 - q)$ by $N(1 - q) \ge 0$.
    2. Divide by $N$, writing $\sqrt{Nq(1 - q)} = N \sqrt{q(1 - q)/N}$. The second term is at most $\varepsilon$ as soon as $N \ge z^2 q(1 - q)/\varepsilon^2$. $\blacksquare$

For example, with $N = 10\,000$ households, $q = 0.02$ and $z = 10$ (so a failure probability of at most $1\%$), the standard deviation is $\sqrt{196} = 14$ and the reserve is $200 + 140 = 340$ dwellings, instead of $10\,000$ spare dwellings held one by one.

This is why insurance companies exist, and why a public reserve of housing can do what private spare dwellings do at a small fraction of the cost. Once households trust such a reserve, they have no reason to keep spare dwellings: $h$ falls, and by point 3 of the theorem on [spare units](#spare-units-as-insurance), both equilibria fall. Once $h(m) \le k - 1$ for every $m$, the bad equilibrium is gone.

#### When disasters strike many at once

The assumption of independence matters. A flood or an earthquake makes many households lose their home at once. Suppose the households are grouped in $J$ regions of $n$ households each, so that $N = nJ$; that two households of the same region have correlation $\omega$; and that households of different regions are independent. Then $X$ has mean $Nq$ and variance $Nq(1 - q)\bigl(1 + (n - 1)\,\omega\bigr)$ ([proof](../foundations/probability.md#correlated-count)), and the reserve, per household, is

$$
\frac{\rho}{N} = q + z\sqrt{\frac{q(1 - q)\bigl(1 + (n - 1)\,\omega\bigr)}{nJ}}.
$$

!!! abstract "Theorem"

    Let $0 \le q \le 1$ and $z \ge 0$.

    1. With $\omega = 0$, this is the reserve per household of the previous theorem.
    2. **More regions.** As $J$ grows with $n$ fixed, the reserve per household tends to $q$.
    3. **Larger regions.** As $n$ grows with $J$ fixed, it tends to $q + z\sqrt{q(1 - q)\,\omega / J}$, which is larger than $q$ when $0 < q < 1$, $z > 0$ and $\omega > 0$.

    Lean: [`reservePerHousehold_indep`, `reserve_many_regions`, `reserve_large_regions`, `large_regions_limit_gt`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Pooling.lean).

??? note "Proof"

    1. Replace $\omega$ by $0$.
    2. The quantity under the square root is a constant divided by $J$, which tends to $0$.
    3. Under the square root, $\frac{1 + (n - 1)\,\omega}{n J} = \frac{1}{J}\bigl(\frac{1 - \omega}{n} + \omega\bigr)$, which tends to $\omega / J$. The limit is larger than $q$ because the square root of a positive number is positive. $\blacksquare$

An insurer as large as the region where disasters strike does not get the benefit of pooling, however many households it covers: point 3. Only pooling across many regions that are not hit together does, point 2. So only an actor much larger than the disasters can insure against them cheaply.

## Markets alone, and with a state

We can now compare two economies, with all the parameters of the model at once.

!!! abstract "Theorem"

    1. **Markets alone.** Assume there is no guarantee and no public rehousing ($r_P = 0$), the unemployed cannot pay their rent ($c + R > \beta + a$), and an owner loses something by renting to a tenant who never pays ($V - t + L > 0$). Then in every equilibrium,

        $$
        m \ \ge\ \frac{b_0}{b_0 + f_S + p}, \qquad\text{where}\qquad b_0 = \sigma + \frac{e\, s}{s + f + \sigma + e},
        $$

        whatever the number of dwellings $k$, the spare dwellings $h$ and the rate $\mu$. This bound is positive if and only if $\sigma > 0$, or $s > 0$ and $e > 0$.
    2. **With a state.** Assume the state guarantees rents, the rent is at least $V - t$, and $h(m) \le k - 1$ for every $m$. Then the only equilibrium is

        $$
        m = \frac{\sigma}{\sigma + f_S + \mu + r_P + p}.
        $$

    3. **Functional zero.** If $\sigma > 0$, every equilibrium of every economy has $m > 0$. But for every $\varepsilon > 0$ there is a rate $r_P$ of public rehousing with

        $$
        \frac{\sigma}{\sigma + f_S + \mu + r_P + p} < \varepsilon \qquad\text{and}\qquad \frac{1}{f_S + \mu + r_P + p} < \varepsilon.
        $$

    Lean: [`Economy.laissez_faire`, `Economy.laissez_faire_pos`, `Economy.with_guarantee`, `Economy.street_pos`, `Economy.functional_zero`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Economy.lean).

??? note "Proof"

    1. Without a guarantee and with $c + R > \beta + a$, we have $s_A = s$, so $b = b_0$. An applicant without a job does not pay, so they bring $-L < V - t$, and owners refuse them: $\mathbf{1}_U = 0$ and $r \le f_S$. Then $m_0 = \frac{b_0}{b_0 + r + p} \ge \frac{b_0}{b_0 + f_S + p}$, and $m \ge m_0$ by $\eqref{eq:equilibrium}$. The bound is positive if and only if $b_0 > 0$, which is point 1 of the theorem on [what is forced](#what-is-forced) with $s_A = s$.
    2. With a guarantee, $s_A = 0$, so $b = \sigma$; and every applicant brings $R \ge V - t$ by point 3 of the theorem on [refusing tenants](#why-owners-refuse-tenants), so $r = f_S + \mu + r_P$. Since $1 - k + h(m) \le 0 \le m_0$, $\eqref{eq:equilibrium}$ reads $m = m_0 = \frac{\sigma}{\sigma + f_S + \mu + r_P + p}$.
    3. In every economy $b \ge \sigma > 0$, so $m_0 > 0$ and $m \ge m_0 > 0$. For the second part, take $r_P = (\sigma + 2) / \varepsilon$. Then $\varepsilon\,(\sigma + f_S + \mu + r_P + p) \ge \sigma + 2 > \sigma$ and $\varepsilon\,(f_S + \mu + r_P + p) \ge \sigma + 2 > 1$. $\blacksquare$

By the theorem on [lower rents](#why-lower-rents-do-not-help), the assumption $c + R > \beta + a$ of point 1 holds at every rent owners accept as soon as $\beta + a - c < V - t$. Point 1 then says that in a market of private owners, people stay in the street until they find a job or die, and the number of dwellings does not enter the bound at all: building can remove the stock term, not the flow term. Point 2 says what an actor that guarantees rents achieves: households lose their home only for reasons outside the economy ($\sigma$), and owners accept everyone. Point 3 is the meaning of "functional zero": not zero, but as rare and as brief as we decide to pay for.

## Who pays

The guarantee, the public reserve and the care cost money. This section asks who will pay for them.

### Everybody wants it done, nobody wants to pay

Each of $n$ people has an amount $w$ and chooses how much, $x_i$ between $0$ and $w$, to give to a common project: housing everyone, for instance. Every unit given returns $\gamma$ to **each** person, giver or not: fewer people in the street, less disease, and for everyone the knowledge that they too would be rehoused. Person $i$ keeps what they did not give and receives $\gamma$ times the total:

$$
\pi_i = w - x_i + \gamma \sum_{j=1}^{n} x_j.
$$

Assume $w > 0$ and $\frac{1}{n} < \gamma < 1$. A unit given returns $\gamma < 1$ to the giver, so giving costs them something. It returns $\gamma\,n > 1$ to the group as a whole, so giving is worth it collectively.

!!! abstract "Theorem"

    1. Whatever the others do, giving nothing never lowers a person's payoff.
    2. The only equilibrium, in which nobody gains by changing their own contribution, is that nobody gives.
    3. If everyone gives everything, **every** person gets $\gamma\,n\,w > w$: more than in the equilibrium.

    Lean: [`zero_dominant`, `nash_iff_zero`, `all_contribute_better`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/PublicGoods.lean).

??? note "Proof"

    Separate person $i$'s contribution from the others' total $S$: $\pi_i = w - x_i + \gamma\,(x_i + S)$. If $i$ changes their contribution from $x_i$ to $y$, with $S$ unchanged, their payoff changes by

    $$
    \bigl(w - y + \gamma(y + S)\bigr) - \bigl(w - x_i + \gamma(x_i + S)\bigr) = (1 - \gamma)(x_i - y).
    $$

    1. With $y = 0$, the change is $(1 - \gamma)\,x_i \ge 0$.
    2. If some $x_i > 0$, person $i$ gains $(1 - \gamma)\,x_i > 0$ by switching to $0$, so this is not an equilibrium. If all $x_i = 0$, switching to any $y \ge 0$ changes $i$'s payoff by $-(1 - \gamma)\,y \le 0$: nobody gains, so it is an equilibrium.
    3. If all give $w$, each gets $w - w + \gamma\,n\,w = \gamma\,n\,w$. If nobody gives, each gets $w$. Since $\gamma\,n > 1$ and $w > 0$, $\gamma\,n\,w > w$. $\blacksquare$

This is the formal version of "somebody else's problem". It does **not** depend on people being selfish in some moral sense: each one simply does what is best for them given what the others do.

### Voting for a tax

Compulsory contributions, that is taxes, are the usual way out: everyone pays the same amount $\tau$, decided by a vote.

!!! abstract "Theorem"

    1. **Unanimity.** If everyone pays $\tau$, each person gets $w + (\gamma\,n - 1)\,\tau$. When $\gamma\,n > 1$, this increases with $\tau$: everyone votes for the largest tax, although nobody would give voluntarily.
    2. **Unequal benefits.** Suppose a unit of the total returns $g_i$ to person $i$. Then person $i$ gains from a tax $\tau > 0$ if and only if $g_i\, n > 1$, while the group as a whole gains if and only if $g_1 + \dots + g_n > 1$.
    3. With $n = 5$ people and $g = (0.9, 0.1, 0.1, 0.1, 0.1)$, the group gains ($\sum g_i = 1.3 > 1$), but four people out of five lose ($g_i\, n = 0.5 < 1$): the tax loses the vote.

    Lean: [`payoff_uniform`, `uniform_tax_mono`, `payoffVal_gain_iff`, `total_gain_iff`, `concentrated_benefits`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/PublicGoods.lean).

??? note "Proof"

    1. Each person keeps $w - \tau$ and receives $\gamma\, n\, \tau$. The coefficient of $\tau$ is $\gamma\, n - 1 > 0$.
    2. Person $i$ gets $w - \tau + g_i\, n\, \tau$, which exceeds $w$ if and only if $(g_i\, n - 1)\,\tau > 0$. Summing over $i$, the group gets $n\,w + n\,\tau\,(\sum_i g_i - 1)$, which exceeds $n\,w$ if and only if $\sum_i g_i > 1$.
    3. $0.9 + 4 \times 0.1 = 1.3$ and $0.1 \times 5 = 0.5$. $\blacksquare$

A collective decision gets out of the dilemma of the previous section, but only if the benefits are shared widely enough. When they are concentrated on those most at risk of losing their home, a measure worth more than it costs can lose the vote. Insurance changes this: a voter who sees that they might one day need the guarantee values it more, so $g_i$ grows with the risk each voter sees for themselves.

### Regions

The state is not one actor. Suppose $J$ regions each decide how many people $y_j$ to house, at a cost $c_H$ per person. A person housed is worth $B$ to the country as a whole, and since people in the street move from one region to another, this benefit is shared equally between the regions. Region $j$ gets

$$
-c_H\, y_j + \frac{B}{J} \sum_{k=1}^{J} y_k.
$$

!!! abstract "Theorem"

    1. This is $c_H$ times the payoff of the public goods game, minus a constant, with $\gamma = \frac{B}{J\, c_H}$.
    2. If $\frac{B}{J} \le c_H$, housing nobody is the best choice for each region, whatever the others do.
    3. If $c_H < B$ and $Y > 0$, every region is better off when all house $Y$ people each than when none does.
    4. Without mobility, a region keeps the whole benefit of the people it houses, and housing more people pays as soon as $c_H < B$.

    Lean: [`regionPayoff_eq`, `region_zero_dominant`, `regions_all_better`, `region_alone_houses`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/PublicGoods.lean).

??? note "Proof"

    1. With $w = Y$, $c_H\bigl(Y - y_j + \frac{B}{J c_H}\sum_k y_k - Y\bigr) = -c_H\, y_j + \frac{B}{J} \sum_k y_k$.
    2. $\frac{B}{J} \le c_H$ means $\gamma \le 1$; apply point 1 of the public goods theorem, and multiply by $c_H > 0$.
    3. If all house $Y$, each region gets $-c_H Y + B\, Y > 0$, the payoff when none does.
    4. The payoff is $(B - c_H)\, y_j$, which increases with $y_j$. $\blacksquare$

When $\frac{B}{J} < c_H < B$, the regions play the public goods game among themselves. Mobility turns housing into a good that each region pays for alone and shares with all, and a region that houses more people may even attract more people to house. So funding has to come from the level that gets the whole benefit: the country, not the city.

## What is forced, and what is not

| Mechanism | Where in the model | Forced? | Under which assumption | What removes it |
|---|---|---|---|---|
| Unemployment | $u > 0$ | Yes | Jobs end ($s > 0$), finding one takes time | Nothing removes it; it can be made small |
| Homes lost for other reasons | $b \ge \sigma$ | Yes, at every moment | $\sigma > 0$ | Nothing removes it; rehousing makes it brief |
| Eviction after a lost job | $b > \sigma$ | No | Income without a job below subsistence and rent | A benefit that covers the rent, a guarantee |
| Lack of resources | — | No | Output above subsistence and rent | — |
| Rents that do not fall | $\eqref{eq:canpay}$ | Yes | $\beta + a - c < V - t$ | Higher benefits, a vacancy tax |
| Housing aid captured by owners | $\eqref{eq:canpay}$ | Yes, entirely | Fixed supply ($\eta = 0$) | Building, a guarantee, public ownership |
| Owners refusing applicants | $T$ | Yes | Applicants who cannot pay, a loss on default | A guarantee, public rehousing |
| Empty dwellings next to people in the street | $T$ | Yes, even with a surplus | An empty dwelling is worth more than a risky tenant | A vacancy tax, a guarantee, public ownership |
| Protection of tenants | $b$ and $T$ | A trade-off | The loss on default grows when evictions slow | A guarantee |
| Deaths in the street | $D = p\,m$ | Yes, while $m > 0$ | The street kills ($p > 0$) | Prevention, rehousing, care |
| Chronic homelessness | $T$ | Most of the street at a given moment | The street damages those who stay | Rapid rehousing, offers without conditions |
| Refused offers | $T$ | Only for those who refuse every offer | Offers with conditions | Better offers |
| Too few dwellings | stock term | Yes, possibly locally | $k < 1$, or a shortage in some regions | Building |
| Spare dwellings as insurance | stock term | Possibly, with a bad equilibrium | Owners insure themselves | A pooled public reserve |
| Disasters | reserve | A larger reserve | Correlated losses | Pooling across regions |
| Nobody pays for the remedies | — | Yes | Voluntary contributions, concentrated benefits, mobility between regions | Taxes decided for the whole country |

Taken together, the model says this. Homelessness is necessary in one sense: as long as homes are lost for reasons nobody controls, there are people in the street at every moment, as there are people between jobs. In that sense it can be made rare and brief, but not zero.

The large homelessness of a market of private owners is necessary in another sense: its bound holds whatever the number of dwellings, because it comes from individually rational choices. Owners compare two numbers, households insure themselves, contributors leave the cost to others, voters and regions protect their own budget. Getting out of it requires a collective decision, and always the same kind of actor: one that **pools risks** (guarantees, reserves, insurance across regions) and **can raise taxes** to pay for it.

And it is not necessary in the sense of the counting bound or of the resources: nothing in the amounts forces it.

## What the model still leaves out

The model puts every mechanism of this page into a single formula, but it still leaves out, among other things:

- **prices that respond**: apart from the section on housing aid, rents, wages and the value of empty dwellings are fixed. A guarantee may raise rents, as an aid does, and a vacancy tax may lower the price of dwellings;
- **time**: the model compares steady states. It says nothing about how long it takes to go from one to another, and building takes years;
- **people without rights**: some people, for instance undocumented migrants, have no right to benefits or to public housing, so that for them $\beta = 0$ and $r_P = 0$ whatever the policy;
- **discrimination**: owners may refuse applicants for reasons other than their risk of not paying;
- **hidden homelessness**: people staying with friends or in a car count as housed in the model;
- **differences between people**: apart from the section on the chronic stage, all households have the same rates. In reality $\sigma$, $p$ and the rates of finding a job differ widely from one person to another, and the formulas apply group by group;
- **the numbers**: none of the parameters is measured.

These do not change the structure of the conclusion. They change the values of the parameters, and they explain why "functional zero", where homelessness is rare, brief and does not recur, is a more realistic goal than exactly zero.
