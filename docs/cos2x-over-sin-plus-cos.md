# The integral of $\dfrac{\cos 2x}{\sin x + \cos x}$

The goal of this page is to compute

$$
\int \frac{\cos 2x}{\sin x + \cos x} \, dx
$$

and to justify every identity used along the way. Unlike [the integral of $\tan^5 x \sec^3 x$](tan5-sec3.md), there is no substitution here: the whole difficulty is to rewrite the fraction until it simplifies. Once the right identity is found, the integral is immediate.

The answer is

$$
\boxed{\int \frac{\cos 2x}{\sin x + \cos x} \, dx = \sin x + \cos x + C}
$$

on any interval where $\sin x + \cos x \neq 0$.

## The toolbox

Three facts are needed. Each one is stated, then proved from more basic facts. We take for granted that $\sin' = \cos$, $\cos' = -\sin$, $\sin 0 = 0$, $\cos 0 = 1$, and the identity $\sin^2 x + \cos^2 x = 1$, which is proved on [the previous page](tan5-sec3.md#2-the-pythagorean-identity-in-its-tangent-form).

### 1. The addition formulas

!!! abstract "Identity"

    For all real $a$ and $b$,

    \begin{equation}
    \begin{aligned}
    \cos(a + b) &= \cos a \cos b - \sin a \sin b, \\
    \sin(a + b) &= \sin a \cos b + \cos a \sin b.
    \end{aligned}
    \label{eq:add}
    \end{equation}

??? note "Proof"

    Fix $b$, and measure how far each formula is from being true:

    $$
    f(a) = \cos(a+b) - \cos a \cos b + \sin a \sin b, \qquad
    g(a) = \sin(a+b) - \sin a \cos b - \cos a \sin b.
    $$

    We want to show that $f$ and $g$ are zero. Differentiating with respect to $a$ ($b$ is a constant):

    $$
    \begin{aligned}
    f'(a) &= -\sin(a+b) + \sin a \cos b + \cos a \sin b = -g(a), \\
    g'(a) &= \cos(a+b) - \cos a \cos b + \sin a \sin b = f(a).
    \end{aligned}
    $$

    Now look at $f^2 + g^2$, which is zero exactly when both $f$ and $g$ are:

    $$
    \bigl(f^2 + g^2\bigr)' = 2 f f' + 2 g g' = -2 f g + 2 g f = 0.
    $$

    So $f^2 + g^2$ is constant. At $a = 0$, $f(0) = \cos b - \cos b = 0$ and $g(0) = \sin b - \sin b = 0$, so the constant is $0$. Hence $f = g = 0$ everywhere. $\blacksquare$

    There is also a geometric proof, by computing in two ways the distance between the points of the unit circle at angles $a + b$ and $0$, and at angles $a$ and $-b$. The proof above has the advantage of using nothing but derivatives.

### 2. The double-angle formula for $\cos$, and its three forms

!!! abstract "Identity"

    \begin{equation}
    \cos 2x = \cos^2 x - \sin^2 x. \label{eq:double}
    \end{equation}

??? note "Proof"

    Take $a = b = x$ in the first line of $\eqref{eq:add}$:

    $$
    \cos(x + x) = \cos x \cos x - \sin x \sin x = \cos^2 x - \sin^2 x. \qquad \blacksquare
    $$

Using $\sin^2 x + \cos^2 x = 1$ to replace one of the two squares, the same quantity can be written in two other ways:

$$
\cos 2x = \cos^2 x - \sin^2 x = 2\cos^2 x - 1 = 1 - 2\sin^2 x.
$$

The three forms are equally true. Which one to use depends on what we want to do with it: the last two are the ones used to lower a power ($\cos^2 x = \frac{1 + \cos 2x}{2}$), the first one is the only one that **factors**, as we will see.

We will also need the double-angle formula for $\sin$, in the cross-check at the end:

$$
\sin 2x = 2 \sin x \cos x,
$$

which is the second line of $\eqref{eq:add}$ with $a = b = x$.

### 3. The difference of two squares

!!! abstract "Identity"

    \begin{equation}
    A^2 - B^2 = (A - B)(A + B). \label{eq:squares}
    \end{equation}

??? note "Proof"

    Expand the right-hand side:

    $$
    (A - B)(A + B) = A^2 + AB - BA - B^2 = A^2 - B^2,
    $$

    since $AB = BA$. $\blacksquare$

## Finding the simplification

The integrand mixes the angle $2x$ in the numerator and the angle $x$ in the denominator. A first reflex is to bring everything to the same angle, which means expanding $\cos 2x$. But there are three forms to choose from.

The denominator gives the hint. It is $\sin x + \cos x$, and a fraction is easiest to integrate when it simplifies, so we would like the numerator to have a factor $\sin x + \cos x$. Among the three forms of $\cos 2x$, only $\cos^2 x - \sin^2 x$ is a difference of two squares, and by $\eqref{eq:squares}$, with $A = \cos x$ and $B = \sin x$:

$$
\cos^2 x - \sin^2 x = (\cos x - \sin x)(\cos x + \sin x).
$$

The factor we wanted is there.

!!! tip "Why not the other forms?"

    With $2\cos^2 x - 1$ or $1 - 2\sin^2 x$, the numerator has no visible factor in common with the denominator, and one is left with a fraction that has to be attacked by other means (for instance the substitution $t = \tan \frac{x}{2}$, which works but is much longer). When a denominator is given, it is worth asking first which form of the numerator could contain it.

## The computation

**Step 1: expand $\cos 2x$ with $\eqref{eq:double}$.**

$$
\frac{\cos 2x}{\sin x + \cos x} = \frac{\cos^2 x - \sin^2 x}{\sin x + \cos x}.
$$

**Step 2: factor the numerator with $\eqref{eq:squares}$.**

$$
\frac{\cos^2 x - \sin^2 x}{\sin x + \cos x} = \frac{(\cos x - \sin x)(\cos x + \sin x)}{\sin x + \cos x}.
$$

**Step 3: simplify.** Wherever $\sin x + \cos x \neq 0$, the common factor cancels:

$$
\frac{\cos 2x}{\sin x + \cos x} = \cos x - \sin x.
$$

**Step 4: integrate.** Since $\sin' = \cos$ and $\cos' = -\sin$, an antiderivative of $\cos x$ is $\sin x$ and an antiderivative of $-\sin x$ is $\cos x$:

$$
\int \frac{\cos 2x}{\sin x + \cos x} \, dx = \int (\cos x - \sin x) \, dx = \sin x + \cos x + C.
$$

## Where the result holds

The cancellation in step 3 is only allowed where $\sin x + \cos x \neq 0$. To see where that is, use the addition formula $\eqref{eq:add}$ with $a = x$ and $b = \frac{\pi}{4}$, where $\cos \frac{\pi}{4} = \sin \frac{\pi}{4} = \frac{\sqrt{2}}{2}$:

\begin{equation}
\sqrt{2} \, \sin\left(x + \frac{\pi}{4}\right) = \sqrt{2} \left(\sin x \cdot \frac{\sqrt{2}}{2} + \cos x \cdot \frac{\sqrt{2}}{2}\right) = \sin x + \cos x. \label{eq:shift}
\end{equation}

So $\sin x + \cos x = 0$ exactly when $x + \frac{\pi}{4}$ is a multiple of $\pi$, that is for

$$
x = -\frac{\pi}{4} + k\pi, \qquad k \in \Z.
$$

At these points the integrand is not defined, since its denominator is zero. The numerator $\cos 2x$ is zero there as well, and the function $\cos x - \sin x$ fills these holes continuously: the singularities are only apparent. Still, strictly speaking, the formula holds on each interval $\left(-\frac{\pi}{4} + k\pi, \frac{3\pi}{4} + k\pi\right)$, and the constant $C$ may be chosen separately on each of them.

## Checking the result

### By differentiation

$$
\frac{d}{dx} (\sin x + \cos x) = \cos x - \sin x = \frac{(\cos x - \sin x)(\cos x + \sin x)}{\sin x + \cos x} = \frac{\cos^2 x - \sin^2 x}{\sin x + \cos x} = \frac{\cos 2x}{\sin x + \cos x}.
$$

The same identities appear in reverse order: multiplying by $1$ in the form $\frac{\cos x + \sin x}{\sin x + \cos x}$, then $\eqref{eq:squares}$, then $\eqref{eq:double}$.

### By another route

The identity $\eqref{eq:shift}$ suggests writing everything in terms of $y = x + \frac{\pi}{4}$. Then $2x = 2y - \frac{\pi}{2}$, and by $\eqref{eq:add}$ with $\cos \frac{\pi}{2} = 0$, $\sin \frac{\pi}{2} = 1$:

$$
\cos 2x = \cos\left(2y - \frac{\pi}{2}\right) = \cos 2y \cdot 0 + \sin 2y \cdot 1 = \sin 2y = 2 \sin y \cos y,
$$

using the double-angle formula for $\sin$ at the end. The integrand becomes

$$
\frac{\cos 2x}{\sin x + \cos x} = \frac{2 \sin y \cos y}{\sqrt{2} \sin y} = \sqrt{2} \cos y,
$$

wherever $\sin y \neq 0$, which is the same condition as before. Since $dy = dx$,

$$
\int \sqrt{2} \cos y \, dy = \sqrt{2} \sin y + C = \sqrt{2} \sin\left(x + \frac{\pi}{4}\right) + C = \sin x + \cos x + C,
$$

by $\eqref{eq:shift}$ again. Same result, same cancellation, seen in a rotated variable.

### Numerically

On $[0, \frac{\pi}{4}]$, where $\sin x + \cos x$ goes from $1$ to $\sqrt{2}$:

$$
\int_0^{\pi/4} \frac{\cos 2x}{\sin x + \cos x} \, dx = \sqrt{2} - 1 \approx 0.414214,
$$

which agrees with a numerical integration of the original function.

## What to remember

- $\cos 2x$ has three forms: $\cos^2 x - \sin^2 x$, $2\cos^2 x - 1$, $1 - 2\sin^2 x$. All come from the addition formula and $\sin^2 + \cos^2 = 1$.
- Only $\cos^2 x - \sin^2 x$ factors, as $(\cos x - \sin x)(\cos x + \sin x)$. Use it when $\cos x \pm \sin x$ appears in a denominator.
- Before integrating a fraction, ask which form of the numerator could contain the denominator. A cancellation is worth more than any substitution, but it is only valid where the cancelled factor is non-zero.
