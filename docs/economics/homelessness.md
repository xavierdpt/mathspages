# Is homelessness mathematically necessary?

Every country has people without a home, and people who die in the street, despite a productivity that no earlier society came close to. Is this a law of nature, like a conservation law, or the result of choices that could be made differently?

This page builds a series of small models and proves what follows from each one. None of them is meant to be realistic. Each isolates **one mechanism** and asks a precise question: under these assumptions, is a positive number of people without a home *forced*, and if so, what would remove it?

The answer, in short:

- some things are forced, such as a positive amount of unemployment at any moment;
- having enough resources is not the problem: a subsistence floor for everyone is feasible;
- in a market of private owners, homelessness **is** forced, even with more dwellings than people, because owners rationally refuse risky tenants or keep units empty;
- it can be removed only by an actor that pools risks and can raise taxes, and nobody, individually, has an interest in paying for that.

Every theorem on this page is also proved in [Lean](https://github.com/xavierdpt/mathspages/tree/main/lean/MathsPages/Homelessness), a language in which a computer checks each step of a proof. A link after each statement gives the name of the corresponding Lean theorem.

The models are purely mathematical. The numbers in the examples are chosen to make the computations readable, not taken from data.

## Some unemployment is unavoidable

Jobs end: companies close, needs change, skills stop matching what is asked. Finding a new job takes time. Write

- $u$ for the fraction of the labour force without a job,
- $s$ for the rate at which jobs end: in a short time $dt$, a fraction $s\,dt$ of the employed lose their job,
- $f$ for the rate at which the unemployed find one: in the same time, a fraction $f\,dt$ of them do.

The flow into unemployment is $s\,(1 - u)$ and the flow out is $f\,u$. In a steady state they are equal:

\begin{equation}
s\,(1 - u) = f\,u. \label{eq:flows}
\end{equation}

!!! abstract "Theorem"

    If $s > 0$ and $f \ge 0$, the steady state is

    $$
    u = \frac{s}{s + f} > 0.
    $$

    It can be made as small as we like by raising $f$, but it is never zero.

    Lean: [`unemployment_pos`, `unemployment_small`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Unemployment.lean).

??? note "Proof"

    Expanding $\eqref{eq:flows}$ gives $s = (s + f)\,u$, so $u = s / (s + f)$, which is positive since $s > 0$ and $s + f > 0$.

    Given $\varepsilon > 0$, take $f = s / \varepsilon$. Then

    $$
    u = \frac{s}{s + s/\varepsilon} = \frac{\varepsilon}{\varepsilon + 1} < \varepsilon. \qquad \blacksquare
    $$

Everything that makes finding a job slow, such as hiring costs, training that does not match the jobs on offer, or many people retraining for the same jobs at once, keeps $f$ finite. So **someone is always between jobs**. But the theorem says nothing about how long each person stays unemployed, and nothing about whether being unemployed means losing one's home. The step from one to the other is what the rest of the page is about.

## Everybody wants it done, nobody wants to pay

Each of $n$ people has an amount $w$ and chooses how much, $c_i$ between $0$ and $w$, to give to a common project: housing everyone, for instance. Every unit given returns $a$ to **each** person, giver or not. Person $i$ keeps what they did not give and receives $a$ times the total:

$$
\pi_i = w - c_i + a \sum_{j=1}^{n} c_j.
$$

Assume $\frac{1}{n} < a < 1$. A unit given returns $a < 1$ to the giver, so giving costs them something. It returns $a\,n > 1$ to the group as a whole, so giving is worth it collectively.

!!! abstract "Theorem"

    1. Whatever the others do, giving nothing never lowers a person's payoff.
    2. The only equilibrium, in which nobody gains by changing their own contribution, is that nobody gives.
    3. If everyone gives everything, **every** person gets $a\,n\,w > w$: more than in the equilibrium.

    Lean: [`zero_dominant`, `nash_iff_zero`, `all_contribute_better`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/PublicGoods.lean).

??? note "Proof"

    Separate person $i$'s contribution from the others' total $S$: $\pi_i = w - c_i + a\,(c_i + S)$. If $i$ changes their contribution from $c_i$ to $x$, with $S$ unchanged, their payoff changes by

    $$
    \bigl(w - x + a(x + S)\bigr) - \bigl(w - c_i + a(c_i + S)\bigr) = (1 - a)(c_i - x).
    $$

    1. With $x = 0$, the change is $(1 - a)\,c_i \ge 0$.
    2. If some $c_i > 0$, person $i$ gains $(1 - a)\,c_i > 0$ by switching to $0$, so this is not an equilibrium. If all $c_i = 0$, switching to any $x \ge 0$ changes $i$'s payoff by $-(1 - a)\,x \le 0$: nobody gains, so it is an equilibrium.
    3. If all give $w$, each gets $w - w + a\,n\,w = a\,n\,w$. If nobody gives, each gets $w$. Since $a\,n > 1$ and $w > 0$, $a\,n\,w > w$. $\blacksquare$

This is the formal version of "somebody else's problem". It does **not** depend on people being selfish in some moral sense: each one simply does what is best for them given what the others do. The equilibrium is reached only if giving is voluntary. Compulsory contributions, that is taxes, are the usual way out.

## The resources exist

!!! abstract "Theorem"

    If the total output $Y$ is at least $n\,c$, where $c$ is the cost of subsistence, there is a way to share it among the $n$ people that gives each of them at least $c$.

    Lean: [`floor_feasible`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Feasibility.lean).

??? note "Proof"

    Give each person $Y / n$. The total is $Y$, and $Y / n \ge c$ because $Y \ge n\,c$. $\blacksquare$

The proof is trivial, and that is the point. Frictions, risks and disasters make the economy smaller or more uncertain, but as long as output exceeds subsistence for everyone, **no impossibility comes from the amounts**. A guaranteed floor also goes around the labour market: unemployment, which is forced, does not imply destitution, which is not. If destitution exists, it comes from how output is distributed, and the remaining sections look at mechanisms that distribute it badly.

## Deaths in the street

People lose their home at a rate $b$, in people per unit of time. Each person in the street finds a home again at rate $r$ and dies at rate $p$. With $m$ the number of people in the street, a steady state balances inflow and outflow:

$$
b = (r + p)\,m, \qquad\text{so}\qquad m = \frac{b}{r + p}.
$$

The number of deaths per unit of time is then

$$
D = p\,m = \frac{p\,b}{r + p}.
$$

!!! abstract "Theorem"

    With $b, r, p \ge 0$ and $r + p > 0$:

    1. $D > 0$ if and only if $b > 0$ and $p > 0$;
    2. $D$ decreases when $r$ increases;
    3. if $p > 0$, then for every $\varepsilon > 0$ there is a rate $r$ with $D < \varepsilon$.

    Lean: [`deaths_pos_iff`, `deaths_antitone_r`, `deaths_small`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Street.lean).

??? note "Proof"

    1. The denominator is positive, so $D > 0$ if and only if $p\,b > 0$, that is, if and only if both are positive since both are $\ge 0$.
    2. The numerator $p\,b \ge 0$ does not depend on $r$, and the denominator grows with $r$.
    3. Take $r = p\,b / \varepsilon$. If $b = 0$, then $D = 0 < \varepsilon$. Otherwise $r > 0$, and $D < p\,b / r = \varepsilon$, since $r + p > r$. $\blacksquare$

So deaths in the street are positive exactly when **two things** are: people keep losing their home, and the street kills. Neither is a mathematical constant. Prevention lowers $b$, rehousing raises $r$, care lowers $p$. As long as $b > 0$, the model forces some people in the street at any moment, as unemployment did; but how many, and for how long, is a matter of rates that can be changed.

## A counting bound

The first question about housing is whether there are enough dwellings. Count a household as one "person". An **allocation** houses some of the people, each in a dwelling of their own.

!!! abstract "Theorem"

    With $N$ people and $H$ dwellings, every allocation leaves at least $N - H$ people without a home.

    Lean: [`unhoused_ge`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Scarcity.lean).

??? note "Proof"

    No two housed people share a dwelling, so there are at most $H$ housed people. The others, at least $N - H$ of them, have no home. $\blacksquare$

When $H < N$, homelessness is forced by counting alone. But this bound is often far from the observed situation: there can be **more dwellings than people** and still people without a home. Units and people may be in different places, so the bound can bite locally. The next sections show that even in the same place, a surplus of units is not enough.

## Why owners refuse tenants

The owner of a dwelling can rent it at a rent $R$ to a tenant who fails to pay with probability $d$, the risk of default. On a default, the owner loses $L$: unpaid rent, the cost and delay of an eviction, repairs. The expected gain from renting is

$$
g(d) = R\,(1 - d) - d\,L = R - d\,(R + L).
$$

Upkeep and taxes on the dwelling are paid whether it is rented or not, so they do not enter the comparison. The owner rents only if $g(d)$ is at least the value $\theta$ of the best other use of the unit:

\begin{equation}
\theta \le R - d\,(R + L). \label{eq:accept}
\end{equation}

The risk $d$ depends on the tenant: write $d(y)$ for a tenant with income $y$, and assume that it does not increase with income.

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

The first point shows that refusing poor tenants needs no ill will: an owner who simply compares two numbers turns away everyone below an income threshold. The second is counter-intuitive. Rules that protect tenants, such as slow evictions, raise $L$, and so make owners **more** selective: they protect those who already have a home and exclude those who are looking for one. The third shows what removes the threshold: someone else carrying the risk.

## Why dwellings stay empty

The other use of a dwelling may be to **keep it empty**. An empty unit has a value $V$ for its owner: they can move into it, lend it, or sell it free of tenants. If the state taxes vacant units at a rate $t$, the value of keeping it empty becomes $\theta = V - t$, and the owner rents to a tenant with risk $d$ only if

$$
V - t \le R\,(1 - d) - d\,L.
$$

!!! abstract "Theorem"

    1. **A surplus is not enough.** A person refused by the owner of every unit has no home in any allocation that respects the owners' choices, however many units there are.
    2. For every number $H$ of units, there is such a market with **one** person and $H$ units in which that person has no home.
    3. **Vacancy tax.** A tax $t \ge V - g(d)$ makes the owner prefer renting to the tenant.

    Lean: [`refused_unhoused`, `surplus_example`, `accepts_with_tax`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Screening.lean).

??? note "Proof"

    1. If the person were housed, they would live in some unit whose owner accepts them, which contradicts the assumption.
    2. Take every owner with $V = 1$, $t = 0$, and a person who never pays ($d = 1$), with $R = 1$ and $L = 0$. The gain is $1 \cdot 0 - 1 \cdot 0 = 0 < 1$: every owner refuses. Apply point 1.
    3. If $t \ge V - g(d)$, then $V - t \le g(d)$, which is the condition for renting. $\blacksquare$

This explains why empty dwellings and people without a home can coexist in the same place. It also shows which taxes matter. A tax on property in general is paid whether the unit is rented or empty, so it cancels from the comparison and **does not push** owners to rent. Only a tax that falls on empty units changes the decision.

## Who receives a housing benefit?

Instead of providing housing, the state can give tenants an aid $s$ per dwelling, so that they pay $p - s$ when the rent is $p$. Take a demand that decreases with what tenants pay, $a - b\,(p - s)$ with $b > 0$, and a supply that increases with the rent, $c + e\,p$ with $e \ge 0$. The coefficient $e$ measures how fast new dwellings appear when rents rise.

!!! abstract "Theorem"

    The rent at which demand equals supply is

    $$
    p(s) = \frac{a - c + b\,s}{b + e},
    $$

    and the aid raises it by

    $$
    p(s) - p(0) = \frac{b}{b + e}\, s.
    $$

    The fraction $\frac{b}{b + e}$ of the aid goes to the owners. If the number of dwellings cannot change ($e = 0$), the rent rises by the **whole** aid, and tenants pay exactly as much as before.

    Lean: [`eqRent_clears`, `eqRent_unique`, `rent_rise`, `rent_rise_fixed_supply`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Incidence.lean).

??? note "Proof"

    The equation $a - b\,(p - s) = c + e\,p$ is linear in $p$: it is $(b + e)\,p = a - c + b\,s$, whose only solution is $p(s)$ since $b + e > 0$. Subtracting $p(0) = (a - c)/(b + e)$ gives the rise. If $e = 0$, the fraction is $b / b = 1$. $\blacksquare$

An aid paid to tenants raises the rents in proportion to how hard it is to build. This does not make the aid useless: it is the comparison between $b$ and $e$ that decides who benefits. It is also a reason why the state sometimes prefers to **own** dwellings: a public owner sets its own rent, and does not apply the threshold of $\eqref{eq:accept}$.

## Spare units as insurance

Someone who has lost their home once, or who sees many people lose theirs, has a reason to keep a spare unit empty, ready to move into: it is an insurance. But every spare unit is one fewer for others. More people without a home makes owners keep more spare units, which leaves even more people without a home.

Write $h$ for the fraction of people without a home. If owners keep spare units according to the $h$ they see, the next value of $h$ is $F(h)$ for some function $F$, and $F$ is **increasing**. An equilibrium is a fixed point: $F(h) = h$.

!!! abstract "Theorem"

    Let $F : [0, 1] \to [0, 1]$ be increasing.

    1. $F$ has a least equilibrium $h_-$ and a greatest equilibrium $h_+$.
    2. Starting at or above $h_+$, the fraction without a home never falls below $h_+$. Starting at or below $h_-$, it never rises above $h_-$.

    Lean: [`fixed_between`, `iterate_le_lfp`, `gfp_le_iterate`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Hoarding.lean).

??? note "Proof"

    These are the [Knaster–Tarski theorem](../foundations/order.md#knaster-tarski) and the theorem on [staying on one side of a fixed point](../foundations/order.md#stay-above), applied to $F$. $\blacksquare$

When $h_- < h_+$, the same economy, with the same people and the same dwellings, has a good and a bad equilibrium, and **which one it is in depends on its history**. An example shows that this happens with a surplus of units.

### An example

Take a population of $1$ and $1.1$ dwellings: a surplus of $10\%$. Owners keep empty, as insurance, spare units amounting to $2h$ (twice the fraction of people they see without a home), up to $0.4$. The dwellings left to live in number $1.1 - \min(2h, 0.4)$, and if they are all occupied, the fraction without a home becomes

$$
G(h) = \max\bigl(0,\ \min(2h, 0.4) - 0.1\bigr).
$$

!!! abstract "Theorem"

    1. $G$ is increasing and $0 \le G(h) \le 0.3$.
    2. The equilibria in $[0, 1]$ are $h = 0$, $h = 0.1$ and $h = 0.3$.
    3. If $0 < h < 0.1$, then $G(h) < h$: homelessness shrinks.
    4. If $0.1 < h < 0.3$, then $h < G(h) \le 0.3$: homelessness grows, without passing $0.3$.

    Lean: [`G_mono`, `G_le`, `G_fixed_iff`, `G_lt_of_small`, `lt_G_of_middle`](https://github.com/xavierdpt/mathspages/blob/main/lean/MathsPages/Homelessness/Hoarding.lean).

??? note "Proof"

    1. $\min(2h, 0.4)$ is increasing in $h$, and so is $\max(0, \cdot - 0.1)$. Since $\min(2h, 0.4) \le 0.4$, we have $G(h) \le 0.3$.
    2. If $2h \le 0.4$, then $G(h) = \max(0, 2h - 0.1)$. Either $2h - 0.1 \ge 0$ and $G(h) = h$ gives $h = 0.1$; or $2h - 0.1 < 0$ and $G(h) = 0 = h$. If $2h \ge 0.4$, then $G(h) = 0.3$, and $G(h) = h$ gives $h = 0.3$. Conversely, $G(0) = 0$, $G(0.1) = 0.1$ and $G(0.3) = 0.3$.
    3. For $0 < h < 0.1$: $\min(2h, 0.4) - 0.1 \le 2h - 0.1 < h$, and $0 < h$, so $G(h) < h$.
    4. For $0.1 < h \le 0.2$: $G(h) = 2h - 0.1 > h$. For $0.2 \le h < 0.3$: $G(h) = 0.3 > h$. The bound $G(h) \le 0.3$ is point 1. $\blacksquare$

The middle equilibrium $0.1$ is a tipping point. Below it, the economy returns towards nobody without a home. A shock that pushes $h$ above it, such as an economic crisis or a natural disaster, sends the economy up towards $30\%$, and by the previous theorem it stays at or above $0.3$ once there, **even after the shock is over**. This happens with $10\%$ more dwellings than people: every owner keeps spare units rationally, and together they create the shortage they are insuring against. Bank runs have the same structure.

## Pooled insurance needs far fewer units

Self-insurance is costly: if each of $N$ households keeps a spare unit, that is $N$ units. A common reserve only has to cover the households that actually lose their home at the same time.

Assume each household loses its home with probability $q$, independently of the others. The number $X$ who do has mean $Nq$ and standard deviation $\sigma = \sqrt{Nq(1 - q)}$ ([admitted](../foundations/probability.md#binomial)). By [Chebyshev's inequality](../foundations/probability.md#chebyshev), $X$ exceeds $Nq + z\sigma$ with probability at most $1/z^2$. So a reserve of

$$
\rho = Nq + z\sqrt{Nq(1 - q)}
$$

units is enough, except with probability at most $1/z^2$.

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

For example, with $N = 10\,000$ households, $q = 0.02$ and $z = 10$ (so a failure probability of at most $1\%$), $\sigma = \sqrt{196} = 14$ and the reserve is $200 + 140 = 340$ units, instead of $10\,000$ spare units held one by one.

This is why insurance companies exist, and why a public reserve of housing can do what private spare units do at a small fraction of the cost. Once households trust such a reserve, they have no reason to keep spare units, and in the model of the previous section $F$ moves down, which can remove the bad equilibrium.

The assumption of independence matters. A natural disaster makes many households lose their home at once, and then the count is far from independent. Pooling over a larger area, or over time, restores part of the benefit. Only an actor much larger than the disaster can do that.

## What is forced, and what is not

| Mechanism | Forced? | Under which assumption | What removes it |
|---|---|---|---|
| Unemployment at any moment | Yes | Jobs end ($s > 0$), finding one takes time | Nothing removes it; it can be made small |
| Funding a common project | Yes, it is not funded | Voluntary contributions | Compulsory contributions (taxes) |
| Lack of resources | No | Output above subsistence | — |
| Deaths in the street | Yes, while people lose their home and the street kills | $b > 0$ and $p > 0$ | Prevention, rehousing, care |
| Too few dwellings | Yes, locally | $H < N$ | Building |
| Owners refusing tenants | Yes | Default risk and loss on default | Guarantees, public ownership |
| Empty dwellings | Yes, even with a surplus | Empty units are worth more than risky tenants | Vacancy taxes, public ownership |
| Hoarding as insurance | Possibly, with a bad equilibrium | Owners insure themselves | Pooled public reserve |

Taken together, the models say this. In a decentralised economy, where each person, owner and company does what is best for them, a positive number of people without a home is forced, and having more dwellings than people does not prevent it. What removes it is always the same kind of actor: one that **pools risks** (guarantees, reserves, insurance) and **can raise taxes** (to pay for it). And the game of the second section shows why no one, individually, wants to pay for such an actor.

So homelessness is not necessary in the sense of the counting bound, which nothing can get around. It is necessary in the sense of the public goods game: it is the equilibrium of individually rational choices, and getting out of it requires a collective decision.

## What the models leave out

Each model isolates one mechanism. They leave out, among other things:

- illness, addiction, and people fleeing violence, which make some people lose their home and stay in the street for reasons the models do not represent;
- people who refuse the help offered, so that even a perfect system would not reach exactly zero;
- the fact that the state that should pool the risks is itself made of voters, regions and administrations, which play the public goods game among themselves: a city that houses more people may attract more people to house.

These do not change the structure of the conclusion. They change the values of the parameters, and they explain why "functional zero", where homelessness is rare, brief and does not recur, is a more realistic goal than exactly zero.
