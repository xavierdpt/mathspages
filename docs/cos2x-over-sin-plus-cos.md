---
title: The integral of cos 2x / (sin x + cos x)
---

# The integral of $\dfrac{\cos 2x}{\sin x + \cos x}$

The goal of this page is to compute

$$
\int \frac{\cos 2x}{\sin x + \cos x} \, dx
$$

and to show where every identity is used and why. Unlike [the integral of $\tan^5 x \sec^3 x$](tan5-sec3.md), there is no substitution here: the whole difficulty is to rewrite the fraction until it simplifies. Once the right identity is found, the integral is immediate.

The answer is

$$
\boxed{\int \frac{\cos 2x}{\sin x + \cos x} \, dx = \sin x + \cos x + C}
$$

on any interval where $\sin x + \cos x \neq 0$.

## What we use

Every fact below is proved on a [foundations](foundations/trigonometry.md) page, linked next to it.

**The double-angle formula for $\cos$**, in its three forms. ([Proof](foundations/trigonometry.md#double-angle).)

\begin{equation}
\cos 2x = \cos^2 x - \sin^2 x = 2\cos^2 x - 1 = 1 - 2\sin^2 x. \label{eq:double}
\end{equation}

The three forms are equally true. Which one to use depends on what we want to do with it: the last two are the ones used to lower a power, the first one is the only one that **factors**, as we will see.

**The difference of two squares.** ([Proof](foundations/algebra.md#difference-of-squares).)

\begin{equation}
A^2 - B^2 = (A - B)(A + B). \label{eq:squares}
\end{equation}

**Sine plus cosine.** ([Proof](foundations/trigonometry.md#sin-plus-cos).)

\begin{equation}
\sin x + \cos x = \sqrt{2}\, \sin\left(x + \frac{\pi}{4}\right), \label{eq:shift}
\end{equation}

which is zero exactly when $x = -\frac{\pi}{4} + k\pi$, $k \in \Z$. We need it to know where the result holds, and for the cross-check at the end.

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

**Step 4: integrate.** Since $\sin' = \cos$ and $\cos' = -\sin$ ([derivatives](foundations/derivatives.md#starting-point)), an antiderivative of $\cos x$ is $\sin x$ and an antiderivative of $-\sin x$ is $\cos x$:

$$
\int \frac{\cos 2x}{\sin x + \cos x} \, dx = \int (\cos x - \sin x) \, dx = \sin x + \cos x + C.
$$

## Where the result holds

The cancellation in step 3 is only allowed where $\sin x + \cos x \neq 0$. By $\eqref{eq:shift}$, this excludes exactly the points

$$
x = -\frac{\pi}{4} + k\pi, \qquad k \in \Z,
$$

for instance $x = \frac{3\pi}{4}$, where $\sin x = \frac{\sqrt{2}}{2}$ and $\cos x = -\frac{\sqrt{2}}{2}$.

At these points the integrand is not defined, since its denominator is zero. The numerator $\cos 2x$ is zero there as well, and the function $\cos x - \sin x$ fills these holes continuously: the singularities are only apparent. Still, strictly speaking, the formula holds on each interval $\left(-\frac{\pi}{4} + k\pi, \frac{3\pi}{4} + k\pi\right)$, and the constant $C$ may be chosen [separately on each of them](foundations/antiderivatives.md#constant).

## Checking the result

### By differentiation

$$
\frac{d}{dx} (\sin x + \cos x) = \cos x - \sin x = \frac{(\cos x - \sin x)(\cos x + \sin x)}{\sin x + \cos x} = \frac{\cos^2 x - \sin^2 x}{\sin x + \cos x} = \frac{\cos 2x}{\sin x + \cos x}.
$$

The same identities appear in reverse order: multiplying by $1$ in the form $\frac{\cos x + \sin x}{\sin x + \cos x}$, then $\eqref{eq:squares}$, then $\eqref{eq:double}$.

### By another route

The identity $\eqref{eq:shift}$ suggests writing everything in terms of $y = x + \frac{\pi}{4}$. Then $2y = 2x + \frac{\pi}{2}$, and by the [addition formula](foundations/trigonometry.md#addition) for $\sin$, with $\cos \frac{\pi}{2} = 0$ and $\sin \frac{\pi}{2} = 1$:

$$
\sin 2y = \sin\left(2x + \frac{\pi}{2}\right) = \sin 2x \cdot 0 + \cos 2x \cdot 1 = \cos 2x.
$$

With the [double-angle formula](foundations/trigonometry.md#double-angle) for $\sin$, $\cos 2x = \sin 2y = 2 \sin y \cos y$. The integrand becomes

$$
\frac{\cos 2x}{\sin x + \cos x} = \frac{2 \sin y \cos y}{\sqrt{2} \sin y} = \sqrt{2} \cos y,
$$

wherever $\sin y \neq 0$, which is the same condition as before. Since $dy = dx$,

$$
\int \sqrt{2} \cos y \, dy = \sqrt{2} \sin y + C = \sqrt{2} \sin\left(x + \frac{\pi}{4}\right) + C = \sin x + \cos x + C,
$$

by $\eqref{eq:shift}$ again. Same result, same cancellation, seen in a rotated variable.

### Numerically

On $[0, \frac{\pi}{4}]$, where $\sin x + \cos x$ goes from $1$ to $\sqrt{2}$, the [fundamental theorem of calculus](foundations/antiderivatives.md#starting-point) gives

$$
\int_0^{\pi/4} \frac{\cos 2x}{\sin x + \cos x} \, dx = \sqrt{2} - 1 \approx 0.414214,
$$

which agrees with a numerical integration of the original function.

## What to remember

- $\cos 2x$ has three forms: $\cos^2 x - \sin^2 x$, $2\cos^2 x - 1$, $1 - 2\sin^2 x$. All come from the addition formula and $\sin^2 + \cos^2 = 1$.
- Only $\cos^2 x - \sin^2 x$ factors, as $(\cos x - \sin x)(\cos x + \sin x)$. Use it when $\cos x \pm \sin x$ appears in a denominator.
- Before integrating a fraction, ask which form of the numerator could contain the denominator. A cancellation is worth more than any substitution, but it is only valid where the cancelled factor is non-zero.
