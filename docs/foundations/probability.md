# Probability

Facts from probability that other pages use without proof.

## Mean and variance of a count {#binomial}

!!! info "Admitted"

    Let each of $N$ independent events happen with probability $q$, and let $X$ be the number of them that happen. Then $X$ has mean $\mu = Nq$ and variance $\sigma^2 = N q (1 - q)$.

## Chebyshev's inequality {#chebyshev}

!!! info "Admitted"

    Let $X$ be a random variable with mean $\mu$ and standard deviation $\sigma > 0$. For every $z > 0$,

    $$
    P\bigl(X \ge \mu + z\sigma\bigr) \le \frac{1}{z^2}.
    $$

This is the two-sided inequality $P(\abs{X - \mu} \ge z\sigma) \le 1/z^2$, applied to one side only. It holds for every distribution, which makes it crude but safe: for a count of many independent events the true probability is much smaller.

## Variance of a sum {#variance-of-sum}

!!! info "Admitted"

    Let $X_1, \dots, X_N$ be random variables. The mean of $X_1 + \dots + X_N$ is the sum of their means, and its variance is the sum of all their covariances:

    $$
    \operatorname{Var}(X_1 + \dots + X_N) = \sum_{i=1}^{N} \sum_{j=1}^{N} \operatorname{Cov}(X_i, X_j),
    $$

    where $\operatorname{Cov}(X_i, X_i) = \operatorname{Var}(X_i)$. The **correlation** of $X_i$ and $X_j$ is $\operatorname{Cov}(X_i, X_j)$ divided by the product of their standard deviations. It is $0$ when $X_i$ and $X_j$ are independent.

## A count with correlated groups {#correlated-count}

!!! abstract "Theorem"

    Let $N = nJ$ events, divided into $J$ groups of $n$, each happen with probability $q$. Assume that two events of the same group have correlation $\omega$, and that events of different groups are independent. Then the number $X$ of events that happen has mean $Nq$ and variance

    $$
    \operatorname{Var}(X) = N q (1 - q) \bigl(1 + (n - 1)\,\omega\bigr).
    $$

??? note "Proof"

    Let $X_i$ be $1$ if event $i$ happens and $0$ otherwise, so that $X = X_1 + \dots + X_N$. By the [mean and variance of a count](#binomial) with a single event, each $X_i$ has mean $q$ and variance $q (1 - q)$. By the [variance of a sum](#variance-of-sum), $X$ has mean $Nq$, and its variance is the sum of $\operatorname{Cov}(X_i, X_j)$ over all pairs $(i, j)$:

    - the $N$ pairs with $i = j$ give $q(1 - q)$ each;
    - for each $i$, the $n - 1$ other events $j$ of its group give $\omega \sqrt{q(1-q)} \sqrt{q(1-q)} = \omega\, q (1 - q)$ each;
    - all other pairs give $0$.

    So $\operatorname{Var}(X) = N q(1 - q) + N (n - 1)\, \omega\, q (1 - q)$. $\blacksquare$

With $\omega = 0$, this is the variance of a count of independent events.

## Mean waiting time {#waiting-time}

!!! info "Admitted"

    If an event happens at rate $\lambda > 0$, that is, with probability $\lambda\, dt$ in each short time $dt$, independently of the past, then the mean time until it happens is $1 / \lambda$. If one of two events happens first, at rates $\lambda$ and $\lambda'$, the first one wins with probability $\lambda / (\lambda + \lambda')$.
