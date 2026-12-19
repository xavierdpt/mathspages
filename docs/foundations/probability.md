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
