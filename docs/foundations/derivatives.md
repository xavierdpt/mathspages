# Derivatives

Rules and derivatives that other pages use without proof. The general rules are admitted; the derivatives of $\tan$ and $\sec$ are proved from them.

## Starting point {#starting-point}

!!! info "Admitted"

    For differentiable functions $u$, $v$, $g$ and constants $\lambda$, $\mu$:

    - **Linearity:** $(\lambda u + \mu v)' = \lambda u' + \mu v'$.
    - **Product rule:** $(uv)' = u'v + uv'$.
    - **Chain rule:** $\bigl(u(g(x))\bigr)' = u'\bigl(g(x)\bigr)\, g'(x)$.
    - **Powers:** for every integer $n$, $(x^n)' = n x^{n-1}$ (for $x \neq 0$ if $n < 0$).
    - **Sine and cosine:** $\sin' = \cos$ and $\cos' = -\sin$.

## Zero derivative {#zero-derivative}

!!! info "Admitted"

    A function whose derivative is zero at every point of an **interval** is constant on that interval.

This is a consequence of the mean value theorem. The word *interval* matters. On $(-1, 0) \cup (0, 1)$, the function equal to $0$ on the left part and to $1$ on the right part has a zero derivative everywhere, yet it is not constant.

## Quotient rule {#quotient}

!!! abstract "Rule"

    Wherever $v \neq 0$,

    $$
    \left(\frac{u}{v}\right)' = \frac{u'v - uv'}{v^2}.
    $$

??? note "Proof"

    Write $\dfrac{u}{v} = u \cdot v^{-1}$. By the chain rule and the power rule with $n = -1$, $(v^{-1})' = -v^{-2}\, v'$. Then by the product rule,

    $$
    \left(u \cdot v^{-1}\right)' = u' v^{-1} - u v^{-2} v' = \frac{u' v - u v'}{v^2}. \qquad \blacksquare
    $$

## Derivative of $\tan$ {#tan}

!!! abstract "Identity"

    Wherever $\cos x \neq 0$,

    $$
    \frac{d}{dx} \tan x = \sec^2 x = 1 + \tan^2 x.
    $$

??? note "Proof"

    By the quotient rule,

    $$
    \frac{d}{dx} \frac{\sin x}{\cos x} = \frac{\cos x \cdot \cos x - \sin x \cdot (-\sin x)}{\cos^2 x} = \frac{\cos^2 x + \sin^2 x}{\cos^2 x} = \frac{1}{\cos^2 x} = \sec^2 x,
    $$

    where the numerator was simplified with the [Pythagorean identity](trigonometry.md#pythagorean). The last form, $1 + \tan^2 x$, is the [tangent form](trigonometry.md#tan-squared) of the same identity. $\blacksquare$

## Derivative of $\sec$ {#sec}

!!! abstract "Identity"

    Wherever $\cos x \neq 0$,

    $$
    \frac{d}{dx} \sec x = \sec x \tan x.
    $$

??? note "Proof"

    Write $\sec x = (\cos x)^{-1}$ and use the chain rule, with the power rule for $n = -1$ and $\cos' = -\sin$:

    $$
    \frac{d}{dx} (\cos x)^{-1} = -(\cos x)^{-2} \cdot (-\sin x) = \frac{\sin x}{\cos^2 x}.
    $$

    Then split the fraction into a product:

    $$
    \frac{\sin x}{\cos^2 x} = \frac{1}{\cos x} \cdot \frac{\sin x}{\cos x} = \sec x \tan x. \qquad \blacksquare
    $$

    The two minus signs cancel: one from the power $-1$, one from the derivative of $\cos$.

## Powers of $\sec$ {#sec-power}

!!! abstract "Identity"

    For every integer $k$, wherever $\cos x \neq 0$,

    $$
    \frac{d}{dx} \sec^k x = k \sec^k x \tan x.
    $$

??? note "Proof"

    By the chain rule with the power rule, then the derivative of $\sec$:

    $$
    \frac{d}{dx} (\sec x)^k = k \sec^{k-1} x \cdot \sec x \tan x = k \sec^k x \tan x. \qquad \blacksquare
    $$
