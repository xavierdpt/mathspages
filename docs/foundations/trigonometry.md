# Trigonometric identities

Identities that other pages use without proof. Each one is proved here from the starting point below and from the [derivatives of $\sin$ and $\cos$](derivatives.md#starting-point).

## Starting point {#starting-point}

!!! info "Admitted"

    For every real $x$, $(\cos x, \sin x)$ is the point of the unit circle (the circle of radius $1$ centred at the origin) at angle $x$ from the positive horizontal axis, angles being measured in radians, counterclockwise. In particular:

    - $\cos 0 = 1$, $\sin 0 = 0$ (the point $(1, 0)$),
    - $\cos \frac{\pi}{2} = 0$, $\sin \frac{\pi}{2} = 1$ (the point $(0, 1)$, a quarter turn further),
    - $\sin x = 0$ exactly when $x$ is a multiple of $\pi$ (the points $(\pm 1, 0)$).

!!! info "Admitted: complex exponential"

    Complex numbers $z = x + iy$ with $x, y$ real and $i^2 = -1$, where two complex numbers are equal exactly when their real parts are equal and their imaginary parts are equal. The exponential extends to complex numbers, with

    - **the exponential law:** $e^{z + w} = e^z e^w$ for all complex $z$, $w$,
    - **Euler's formula:** $e^{ix} = \cos x + i \sin x$ for every real $x$.

## Tangent and secant {#tan-sec}

!!! abstract "Definition"

    $$
    \tan x = \frac{\sin x}{\cos x}, \qquad \sec x = \frac{1}{\cos x}.
    $$

Both are defined exactly where $\cos x \neq 0$, that is for $x \neq \frac{\pi}{2} + k\pi$, $k \in \Z$. A result involving them can only hold on an interval avoiding these points.

## Pythagorean identity {#pythagorean}

!!! abstract "Identity"

    $$
    \sin^2 x + \cos^2 x = 1.
    $$

??? note "Proof"

    The point $(\cos x, \sin x)$ is on the unit circle, so its distance to the origin is $1$. By Pythagoras' theorem, the square of the distance from $(a, b)$ to the origin is $a^2 + b^2$. So $\cos^2 x + \sin^2 x = 1$. $\blacksquare$

    One can also prove it with derivatives only: the derivative of $\sin^2 x + \cos^2 x$ is $2 \sin x \cos x - 2 \cos x \sin x = 0$, so the expression is [constant](derivatives.md#zero-derivative), and at $x = 0$ it equals $0 + 1 = 1$.

## Tangent form of the Pythagorean identity {#tan-squared}

!!! abstract "Identity"

    Wherever $\cos x \neq 0$,

    $$
    1 + \tan^2 x = \sec^2 x, \qquad\text{that is}\qquad \tan^2 x = \sec^2 x - 1.
    $$

??? note "Proof"

    Divide the Pythagorean identity by $\cos^2 x$, which is allowed since $\cos x \neq 0$:

    $$
    \frac{\sin^2 x}{\cos^2 x} + \frac{\cos^2 x}{\cos^2 x} = \frac{1}{\cos^2 x},
    \qquad\text{that is}\qquad
    \tan^2 x + 1 = \sec^2 x. \qquad \blacksquare
    $$

It converts **even** powers of $\tan$ into polynomials in $\sec$, and back: $\tan^4 x = (\sec^2 x - 1)^2$. Odd powers cannot be converted without a square root: $\tan x = \pm\sqrt{\sec^2 x - 1}$.

## Addition formulas {#addition}

!!! abstract "Identity"

    For all real $a$ and $b$,

    $$
    \begin{aligned}
    \cos(a + b) &= \cos a \cos b - \sin a \sin b, \\
    \sin(a + b) &= \sin a \cos b + \cos a \sin b.
    \end{aligned}
    $$

??? note "Proof (finding the formulas)"

    We do not need to know the formulas in advance: we only ask what $\cos(a+b)$ and $\sin(a+b)$ are, and let the computation answer. By Euler's formula, they are the real and imaginary parts of one complex number:

    $$
    e^{i(a+b)} = \cos(a+b) + i \sin(a+b).
    $$

    The exponential law splits this number into a product, and Euler's formula expresses each factor with $\cos$ and $\sin$ of $a$ and $b$ alone. Expanding, with $i^2 = -1$,

    $$
    \begin{aligned}
    e^{i(a+b)} = e^{ia}\, e^{ib} &= (\cos a + i \sin a)(\cos b + i \sin b) \\
    &= (\cos a \cos b - \sin a \sin b) + i\,(\sin a \cos b + \cos a \sin b).
    \end{aligned}
    $$

    All of $\cos a$, $\sin a$, $\cos b$, $\sin b$ are real, so both results are written as a real part plus $i$ times a real part. Reading off the real parts gives $\cos(a+b)$, and the imaginary parts give $\sin(a+b)$. $\blacksquare$

    The complex exponential turns the addition of angles into a multiplication, so the formulas come out of expanding a product: there is nothing to guess. The same computation with $e^{2ix} = (e^{ix})^2$ gives the double-angle formulas, and with $e^{inx} = (e^{ix})^n$ the formulas for $\cos nx$ and $\sin nx$.

??? note "Another proof, without complex numbers (checking the formulas)"

    This proof can only check the formulas: it needs to know them in advance, to write down how far each one is from being true. Fix $b$ and let

    $$
    f(a) = \cos(a+b) - \cos a \cos b + \sin a \sin b, \qquad
    g(a) = \sin(a+b) - \sin a \cos b - \cos a \sin b.
    $$

    Differentiating with respect to $a$ ($b$ is a constant):

    $$
    \begin{aligned}
    f'(a) &= -\sin(a+b) + \sin a \cos b + \cos a \sin b = -g(a), \\
    g'(a) &= \cos(a+b) - \cos a \cos b + \sin a \sin b = f(a).
    \end{aligned}
    $$

    Then $\bigl(f^2 + g^2\bigr)' = 2 f f' + 2 g g' = -2 f g + 2 g f = 0$, so $f^2 + g^2$ is [constant](derivatives.md#zero-derivative). At $a = 0$, $f(0) = g(0) = 0$, so the constant is $0$, and $f = g = 0$ everywhere. $\blacksquare$

    It uses only the derivatives of $\sin$ and $\cos$, and avoids admitting the complex exponential. But it does not explain where the formulas come from: it is a proof for someone who already knows the answer.

## Double-angle formulas {#double-angle}

!!! abstract "Identity"

    $$
    \sin 2x = 2 \sin x \cos x, \qquad
    \cos 2x = \cos^2 x - \sin^2 x = 2\cos^2 x - 1 = 1 - 2\sin^2 x.
    $$

??? note "Proof"

    Take $a = b = x$ in the addition formulas:

    $$
    \sin(x + x) = \sin x \cos x + \cos x \sin x = 2 \sin x \cos x,
    \qquad
    \cos(x + x) = \cos^2 x - \sin^2 x.
    $$

    The two other forms of $\cos 2x$ come from the Pythagorean identity, replacing $\sin^2 x$ by $1 - \cos^2 x$, or $\cos^2 x$ by $1 - \sin^2 x$. $\blacksquare$

The three forms of $\cos 2x$ are equally true; which one to use depends on the purpose. The last two lower a power: $\cos^2 x = \frac{1 + \cos 2x}{2}$ and $\sin^2 x = \frac{1 - \cos 2x}{2}$. The first one is the only one that **factors**, as a [difference of two squares](algebra.md#difference-of-squares):

$$
\cos 2x = (\cos x - \sin x)(\cos x + \sin x).
$$

## Values at $\frac{\pi}{4}$ {#pi-over-4}

!!! abstract "Identity"

    $$
    \cos \frac{\pi}{4} = \sin \frac{\pi}{4} = \frac{\sqrt{2}}{2}.
    $$

??? note "Proof"

    Use $\cos 2x = \cos^2 x - \sin^2 x$ with $x = \frac{\pi}{4}$. Since $\cos \frac{\pi}{2} = 0$, we get $\cos^2 \frac{\pi}{4} = \sin^2 \frac{\pi}{4}$. With the Pythagorean identity, both squares equal $\frac{1}{2}$. The angle $\frac{\pi}{4}$ is in the first quadrant, so both values are positive, and equal to $\frac{1}{\sqrt{2}} = \frac{\sqrt{2}}{2}$. $\blacksquare$

## Sine plus cosine {#sin-plus-cos}

!!! abstract "Identity"

    $$
    \sin x + \cos x = \sqrt{2}\, \sin\left(x + \frac{\pi}{4}\right).
    $$

    In particular, $\sin x + \cos x = 0$ exactly when $x = -\frac{\pi}{4} + k\pi$, $k \in \Z$.

??? note "Proof"

    By the addition formula for $\sin$ with $a = x$ and $b = \frac{\pi}{4}$, and the values at $\frac{\pi}{4}$:

    $$
    \sqrt{2} \, \sin\left(x + \frac{\pi}{4}\right) = \sqrt{2} \left(\sin x \cdot \frac{\sqrt{2}}{2} + \cos x \cdot \frac{\sqrt{2}}{2}\right) = \sin x + \cos x.
    $$

    So $\sin x + \cos x = 0$ exactly when $\sin\left(x + \frac{\pi}{4}\right) = 0$, that is when $x + \frac{\pi}{4}$ is a multiple of $\pi$. $\blacksquare$

    Another way to find the zeros: the equation says $\sin x = -\cos x$. Here $\cos x \neq 0$, since otherwise $\sin x = \pm 1$ and the sum would be $\pm 1$. Dividing by $\cos x$ gives $\tan x = -1$.

On the unit circle, these are the two points where the coordinates are opposite, on the line $y = -x$: for instance at $x = \frac{3\pi}{4}$, $\sin x = \frac{\sqrt{2}}{2}$ and $\cos x = -\frac{\sqrt{2}}{2}$.
