# Algebraic identities

Identities that other pages use without proof. Each one is proved here from the starting point below.

## Starting point {#starting-point}

!!! info "Admitted"

    The usual rules of arithmetic for real numbers: for all $a$, $b$, $c$,

    - $a + b = b + a$ and $ab = ba$ (commutativity),
    - $(a + b) + c = a + (b + c)$ and $(ab)c = a(bc)$ (associativity),
    - $a(b + c) = ab + ac$ (distributivity).

## Square of a sum, square of a difference {#square-of-sum}

!!! abstract "Identity"

    $$
    (a + b)^2 = a^2 + 2ab + b^2, \qquad (a - b)^2 = a^2 - 2ab + b^2.
    $$

??? note "Proof"

    By distributivity, then commutativity ($ba = ab$):

    $$
    (a + b)^2 = (a + b)(a + b) = a^2 + ab + ba + b^2 = a^2 + 2ab + b^2.
    $$

    The second identity is the first with $-b$ in place of $b$, since $(-b)^2 = b^2$. $\blacksquare$

For example, with $a = u^2$ and $b = 1$: $(u^2 - 1)^2 = u^4 - 2u^2 + 1$.

## Difference of two squares {#difference-of-squares}

!!! abstract "Identity"

    $$
    A^2 - B^2 = (A - B)(A + B).
    $$

??? note "Proof"

    Expand the right-hand side by distributivity:

    $$
    (A - B)(A + B) = A^2 + AB - BA - B^2 = A^2 - B^2,
    $$

    since $AB = BA$. $\blacksquare$

Read from left to right, it **factors**: a difference of squares always contains the factors $A - B$ and $A + B$. This is what makes it useful when one of these factors appears in a denominator.
