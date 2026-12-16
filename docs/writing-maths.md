# Writing maths

## Inline and display

Inline maths goes between single dollars: `$e^{i\pi} + 1 = 0$` gives $e^{i\pi} + 1 = 0$.

Display maths goes between double dollars, with a blank line before and after:

```latex
$$
\int_{-\infty}^{+\infty} e^{-x^2} \, dx = \sqrt{\pi}
$$
```

$$
\int_{-\infty}^{+\infty} e^{-x^2} \, dx = \sqrt{\pi}
$$

Markdown characters are safe inside formulas: $a_1 * b_1 + a_2 * b_2$, $\{x \in \R \mid |x| < 1\}$.

For a literal dollar sign, write `\$`: \$5.

## Numbered equations

```latex
\begin{equation}
\sum_{k=1}^{n} k = \frac{n(n+1)}{2} \label{eq:sum}
\end{equation}

By $\eqref{eq:sum}$, ...
```

\begin{equation}
\sum_{k=1}^{n} k = \frac{n(n+1)}{2} \label{eq:sum}
\end{equation}

By $\eqref{eq:sum}$, the sum of the first 100 positive integers is $5050$.

## Aligned equations and matrices

$$
\begin{aligned}
(a+b)^2 &= (a+b)(a+b) \\
        &= a^2 + 2ab + b^2
\end{aligned}
$$

$$
A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}, \qquad \det A = -2
$$

## Theorems and proofs

```markdown
!!! abstract "Theorem (Cauchy–Schwarz)"

    For all $u, v$ in an inner product space, ...

??? note "Proof"

    This block is collapsed until the reader clicks on it.
```

!!! abstract "Theorem (Cauchy–Schwarz)"

    For all $u, v$ in an inner product space,

    $$
    \abs{\langle u, v \rangle} \le \norm{u} \, \norm{v}.
    $$

??? note "Proof"

    If $v = 0$, both sides are $0$. Otherwise, let $\lambda = \dfrac{\langle u, v \rangle}{\norm{v}^2}$. Then

    $$
    0 \le \norm{u - \lambda v}^2 = \norm{u}^2 - \frac{\abs{\langle u, v \rangle}^2}{\norm{v}^2},
    $$

    and multiplying by $\norm{v}^2$ gives the result. $\blacksquare$

## Tables

| Function | Derivative |
| -------- | ---------- |
| $x^n$    | $n x^{n-1}$ |
| $\sin x$ | $\cos x$ |
| $\ln x$  | $\dfrac{1}{x}$ |

## Shortcuts

`\N`, `\Z`, `\Q`, `\R`, `\C`, `\abs{x}` and `\norm{x}` are defined for every page:
$\N \subset \Z \subset \Q \subset \R \subset \C$.
Add your own in `docs/javascripts/mathjax.js`.
