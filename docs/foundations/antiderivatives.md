# Antiderivatives

Rules of integration that other pages use without proof. Each one is proved here from the starting point below and from the [rules of differentiation](derivatives.md).

## Starting point {#starting-point}

!!! info "Admitted: fundamental theorem of calculus"

    If $f$ is continuous on $[a, b]$ and $F' = f$ on $[a, b]$, then

    $$
    \int_a^b f(x) \, dx = F(b) - F(a).
    $$

## Antiderivatives and the constant {#constant}

An **antiderivative** of $f$ on a set $D$ is a function $F$ such that $F' = f$ on $D$. The notation $\int f(x) \, dx = F(x) + C$ means: the antiderivatives of $f$ are the functions $F + C$.

!!! abstract "Theorem"

    If $F$ and $G$ are two antiderivatives of $f$ on an **interval** $I$, then $G - F$ is constant on $I$.

??? note "Proof"

    $(G - F)' = f - f = 0$ on $I$, so $G - F$ is constant on $I$ by the [zero derivative rule](derivatives.md#zero-derivative). $\blacksquare$

On a set made of several intervals, such as the domain of $\tan x$ or of $\frac{1}{x}$, the theorem applies to each interval separately: the constant $C$ may take a different value on each of them. For instance, on $\R \setminus \{0\}$, the function equal to $\ln \abs{x}$ for $x < 0$ and to $\ln \abs{x} + 1$ for $x > 0$ is also an antiderivative of $\frac{1}{x}$.

## Linearity {#linearity}

!!! abstract "Rule"

    If $F$ is an antiderivative of $f$ and $G$ of $g$, then $\lambda F + \mu G$ is an antiderivative of $\lambda f + \mu g$, for all constants $\lambda$, $\mu$.

??? note "Proof"

    By linearity of differentiation, $(\lambda F + \mu G)' = \lambda F' + \mu G' = \lambda f + \mu g$. $\blacksquare$

In practice: a polynomial is integrated term by term.

## Power rule {#power-rule}

!!! abstract "Rule"

    For every integer $n \neq -1$,

    $$
    \int u^n \, du = \frac{u^{n+1}}{n+1} + C,
    $$

    on any interval not containing $0$ if $n < -1$.

??? note "Proof"

    By the [power rule for derivatives](derivatives.md#starting-point), $\dfrac{d}{du} \dfrac{u^{n+1}}{n+1} = \dfrac{(n+1)\,u^n}{n+1} = u^n$. The division by $n + 1$ is why $n = -1$ is excluded; that case gives $\ln \abs{u}$. $\blacksquare$

## Substitution {#substitution}

!!! abstract "Rule"

    If $u = g(x)$ with $g$ differentiable, then

    $$
    \int P\bigl(g(x)\bigr)\, g'(x) \, dx = \int P(u) \, du, \qquad\text{evaluated at } u = g(x).
    $$

??? note "Proof"

    This is the [chain rule](derivatives.md#starting-point) read backwards. Let $Q$ be an antiderivative of $P$, so $Q' = P$. By the chain rule,

    $$
    \frac{d}{dx} Q\bigl(g(x)\bigr) = Q'\bigl(g(x)\bigr)\, g'(x) = P\bigl(g(x)\bigr)\, g'(x).
    $$

    So $Q(g(x))$ is an antiderivative of the left-hand side, and $Q(u)$ is an antiderivative of $P(u)$: they agree once $u = g(x)$. $\blacksquare$

In practice, one writes $du = g'(x)\,dx$ and replaces. The rule only works if **every** $x$ in the integrand disappears: what remains must be a function of $u$ alone, times $g'(x)\,dx$.
