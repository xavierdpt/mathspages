# Linear differential equations

Facts about linear differential equations that other pages use without proof.

## Existence and uniqueness {#existence-uniqueness}

!!! info "Admitted"

    Let $a_0, \dots, a_{n-1}$ and $f$ be continuous on an interval $I$, and consider

    $$
    y^{(n)} + a_{n-1}\, y^{(n-1)} + \dots + a_1\, y' + a_0\, y = f.
    $$

    For any $x_0 \in I$ and any numbers $b_0, \dots, b_{n-1}$, this equation has exactly one solution on $I$ such that

    $$
    y(x_0) = b_0, \quad y'(x_0) = b_1, \quad \dots, \quad y^{(n-1)}(x_0) = b_{n-1}.
    $$

For $n = 2$, written $y'' + p\,y' + q\,y = f$: a solution is determined by its value and its slope at one point.

Two features of the statement matter:

- the coefficient of $y^{(n)}$ is $1$. If it is a function that vanishes somewhere, the theorem says nothing at those points;
- the solution exists on the **whole** interval $I$. This is special to linear equations: for a non-linear equation such as $y' = y^2$, the solution with $y(0) = 1$ is $\frac{1}{1 - x}$, which stops existing at $x = 1$.
