# The integral of $\tan^5 x \sec^3 x$

The goal of this page is to compute

$$
\int \tan^5 x \, \sec^3 x \, dx
$$

and, above all, to justify every identity used along the way. The computation itself takes four lines; the point is to see where each line comes from, so that the same method can be used on any integral of the form $\int \tan^m x \sec^n x \, dx$.

The answer is

$$
\boxed{\int \tan^5 x \, \sec^3 x \, dx = \frac{\sec^7 x}{7} - \frac{2\sec^5 x}{5} + \frac{\sec^3 x}{3} + C}
$$

on any interval where $\cos x \neq 0$.

## The toolbox

Five facts are needed. Each one is stated, then proved from more basic facts.

### 1. Definitions

$$
\tan x = \frac{\sin x}{\cos x}, \qquad \sec x = \frac{1}{\cos x}.
$$

Both are defined exactly where $\cos x \neq 0$, that is for $x \neq \frac{\pi}{2} + k\pi$, $k \in \Z$. This is why the result only holds on an interval avoiding these points: the integrand is not even defined there.

### 2. The Pythagorean identity, in its "tangent" form

!!! abstract "Identity"

    \begin{equation}
    \tan^2 x = \sec^2 x - 1. \label{eq:pyth}
    \end{equation}

It comes from the basic identity

\begin{equation}
\sin^2 x + \cos^2 x = 1. \label{eq:sincos}
\end{equation}

??? note "Why $\sin^2 x + \cos^2 x = 1$"

    By definition, $(\cos x, \sin x)$ is the point of the unit circle at angle $x$ from the positive horizontal axis. The unit circle is the set of points at distance $1$ from the origin, and by Pythagoras' theorem the square of the distance from $(a, b)$ to the origin is $a^2 + b^2$. So $\cos^2 x + \sin^2 x = 1$. $\blacksquare$

    One can also prove it without geometry: the derivative of $\sin^2 x + \cos^2 x$ is $2 \sin x \cos x - 2 \cos x \sin x = 0$, so the expression is constant, and at $x = 0$ it equals $0 + 1 = 1$.

Now divide $\eqref{eq:sincos}$ by $\cos^2 x$, which is allowed since $\cos x \neq 0$:

$$
\frac{\sin^2 x}{\cos^2 x} + \frac{\cos^2 x}{\cos^2 x} = \frac{1}{\cos^2 x},
\qquad\text{that is}\qquad
\tan^2 x + 1 = \sec^2 x.
$$

Subtracting $1$ from both sides gives $\eqref{eq:pyth}$. $\blacksquare$

The role of this identity in what follows: it lets us **trade an even power of $\tan$ for a polynomial in $\sec$**. For instance

$$
\tan^4 x = (\tan^2 x)^2 = (\sec^2 x - 1)^2.
$$

Only *even* powers can be traded this way. An odd power such as $\tan x$ would require a square root: $\tan x = \pm\sqrt{\sec^2 x - 1}$, which is not something we want inside an integral.

### 3. The derivative of $\sec$

!!! abstract "Identity"

    \begin{equation}
    \frac{d}{dx} \sec x = \sec x \tan x. \label{eq:dsec}
    \end{equation}

??? note "Proof"

    Write $\sec x = (\cos x)^{-1}$ and use the chain rule, with $\frac{d}{dx}\cos x = -\sin x$:

    $$
    \frac{d}{dx} (\cos x)^{-1} = -(\cos x)^{-2} \cdot (-\sin x) = \frac{\sin x}{\cos^2 x}.
    $$

    Then split the fraction into a product:

    $$
    \frac{\sin x}{\cos^2 x} = \frac{1}{\cos x} \cdot \frac{\sin x}{\cos x} = \sec x \tan x. \qquad \blacksquare
    $$

    The two minus signs cancel: one from the power $-1$, one from the derivative of $\cos$.

The role of this identity: whenever the integrand contains the product $\sec x \tan x \, dx$, the substitution $u = \sec x$ absorbs it entirely, since $du = \sec x \tan x \, dx$.

For comparison, we will also mention the derivative of $\tan$:

$$
\frac{d}{dx} \tan x = \sec^2 x.
$$

??? note "Proof"

    By the quotient rule,

    $$
    \frac{d}{dx} \frac{\sin x}{\cos x} = \frac{\cos x \cdot \cos x - \sin x \cdot (-\sin x)}{\cos^2 x} = \frac{\cos^2 x + \sin^2 x}{\cos^2 x} = \frac{1}{\cos^2 x} = \sec^2 x,
    $$

    where the numerator was simplified with $\eqref{eq:sincos}$. $\blacksquare$

### 4. Substitution

!!! abstract "Rule"

    If $u = g(x)$ with $g$ differentiable, then

    \begin{equation}
    \int P\bigl(g(x)\bigr)\, g'(x) \, dx = \int P(u) \, du, \qquad\text{evaluated at } u = g(x). \label{eq:subst}
    \end{equation}

??? note "Why"

    This is the chain rule read backwards. Let $Q$ be an antiderivative of $P$, so $Q' = P$. By the chain rule,

    $$
    \frac{d}{dx} Q\bigl(g(x)\bigr) = Q'\bigl(g(x)\bigr)\, g'(x) = P\bigl(g(x)\bigr)\, g'(x).
    $$

    So $Q(g(x))$ is an antiderivative of the left-hand side, and $Q(u)$ is an antiderivative of $P(u)$: they agree once $u = g(x)$. $\blacksquare$

In practice, one writes $du = g'(x)\,dx$ and replaces. The rule only works if **every** $x$ in the integrand disappears: what remains must be a function of $u$ alone, times $g'(x)\,dx$.

### 5. Two pieces of algebra

The square of a difference:

$$
(a - b)^2 = a^2 - 2ab + b^2, \qquad\text{so}\qquad (u^2 - 1)^2 = u^4 - 2u^2 + 1.
$$

The power rule for integrals, for $n \neq -1$:

$$
\int u^n \, du = \frac{u^{n+1}}{n+1} + C,
$$

which holds because $\frac{d}{du} \frac{u^{n+1}}{n+1} = \frac{(n+1)\,u^n}{n+1} = u^n$.

## Choosing the substitution

There are two natural candidates, $u = \sec x$ and $u = \tan x$. The question is which one makes every $x$ disappear.

### Trying $u = \sec x$

We need $du = \sec x \tan x \, dx$, so we set aside **one** factor $\sec x$ and **one** factor $\tan x$:

$$
\tan^5 x \sec^3 x = \underbrace{\tan^4 x \, \sec^2 x}_{\text{must become a function of } \sec x} \cdot \underbrace{\sec x \tan x}_{\text{becomes } du / dx}.
$$

What is left contains $\sec^2 x$, which is already a function of $\sec x$, and $\tan^4 x$, an *even* power, which $\eqref{eq:pyth}$ turns into $(\sec^2 x - 1)^2$. Every $x$ disappears. This works.

It works precisely because the power of $\tan$ is **odd**: taking one $\tan$ away leaves an even power.

### Trying $u = \tan x$

We would need $du = \sec^2 x \, dx$, so we set aside $\sec^2 x$:

$$
\tan^5 x \sec^3 x = \tan^5 x \, \sec x \cdot \sec^2 x.
$$

What is left contains $\sec x$, an *odd* power of $\sec$. Turning it into a function of $\tan$ requires $\sec x = \sqrt{1 + \tan^2 x}$ (on an interval where $\cos x > 0$). We get $\int u^5 \sqrt{1 + u^2}\,du$, which can be done, but needs a second substitution. This route is not wrong, only longer.

!!! tip "The general rule for $\int \tan^m x \sec^n x \, dx$"

    - If $m$ is **odd**, set aside $\sec x \tan x$ and take $u = \sec x$; convert the remaining even power of $\tan$ with $\tan^2 = \sec^2 - 1$.
    - If $n$ is **even** (and $n \geq 2$), set aside $\sec^2 x$ and take $u = \tan x$; convert the remaining even power of $\sec$ with $\sec^2 = 1 + \tan^2$.

    Here $m = 5$ is odd and $n = 3$ is odd, so only the first case applies.

## The computation

**Step 1: split off $\sec x \tan x$.**

$$
\int \tan^5 x \, \sec^3 x \, dx = \int \tan^4 x \, \sec^2 x \, \bigl(\sec x \tan x \, dx\bigr).
$$

This only uses $\tan^5 = \tan^4 \cdot \tan$ and $\sec^3 = \sec^2 \cdot \sec$.

**Step 2: convert $\tan^4 x$ with $\eqref{eq:pyth}$.**

$$
\tan^4 x = \left(\tan^2 x\right)^2 = \left(\sec^2 x - 1\right)^2,
$$

so

$$
\int \tan^5 x \, \sec^3 x \, dx = \int \left(\sec^2 x - 1\right)^2 \sec^2 x \, \bigl(\sec x \tan x \, dx\bigr).
$$

**Step 3: substitute $u = \sec x$.** By $\eqref{eq:dsec}$, $du = \sec x \tan x \, dx$, and by $\eqref{eq:subst}$,

$$
\int \tan^5 x \, \sec^3 x \, dx = \int \left(u^2 - 1\right)^2 u^2 \, du.
$$

**Step 4: expand and integrate.** With the square of a difference,

$$
\left(u^2 - 1\right)^2 u^2 = \left(u^4 - 2u^2 + 1\right) u^2 = u^6 - 2u^4 + u^2,
$$

and with the power rule, term by term,

$$
\int \left(u^6 - 2u^4 + u^2\right) du = \frac{u^7}{7} - \frac{2u^5}{5} + \frac{u^3}{3} + C.
$$

**Step 5: go back to $x$.** Replacing $u$ by $\sec x$,

$$
\int \tan^5 x \, \sec^3 x \, dx = \frac{\sec^7 x}{7} - \frac{2\sec^5 x}{5} + \frac{\sec^3 x}{3} + C.
$$

Over the common denominator $105 = 3 \cdot 5 \cdot 7$, this can also be written

$$
\frac{\sec^3 x}{105} \left(15 \sec^4 x - 42 \sec^2 x + 35\right) + C.
$$

## Checking the result

### By differentiation

Let $F(x) = \dfrac{\sec^7 x}{7} - \dfrac{2\sec^5 x}{5} + \dfrac{\sec^3 x}{3}$. By the chain rule and $\eqref{eq:dsec}$, $\dfrac{d}{dx} \sec^k x = k \sec^{k-1} x \cdot \sec x \tan x = k \sec^k x \tan x$. Hence

$$
\begin{aligned}
F'(x) &= \sec^7 x \tan x - 2 \sec^5 x \tan x + \sec^3 x \tan x \\
      &= \sec^3 x \tan x \left(\sec^4 x - 2\sec^2 x + 1\right) \\
      &= \sec^3 x \tan x \left(\sec^2 x - 1\right)^2 \\
      &= \sec^3 x \tan x \cdot \tan^4 x \\
      &= \tan^5 x \sec^3 x.
\end{aligned}
$$

The same identities appear in reverse order: power rule, square of a difference, then $\eqref{eq:pyth}$.

### By another route

Writing everything with $\sin$ and $\cos$ gives a second, independent computation:

$$
\tan^5 x \sec^3 x = \frac{\sin^5 x}{\cos^5 x} \cdot \frac{1}{\cos^3 x} = \frac{\sin^5 x}{\cos^8 x}.
$$

The power of $\sin$ is odd, so set aside one $\sin x$ and convert $\sin^4 x = (1 - \cos^2 x)^2$ using $\eqref{eq:sincos}$. With $v = \cos x$, $dv = -\sin x \, dx$:

$$
\int \frac{\sin^4 x}{\cos^8 x} \sin x \, dx = -\int \frac{(1 - v^2)^2}{v^8} \, dv = -\int \left(v^{-8} - 2v^{-6} + v^{-4}\right) dv.
$$

By the power rule (all exponents are different from $-1$),

$$
-\left(\frac{v^{-7}}{-7} - \frac{2v^{-5}}{-5} + \frac{v^{-3}}{-3}\right) = \frac{v^{-7}}{7} - \frac{2v^{-5}}{5} + \frac{v^{-3}}{3},
$$

and since $v^{-k} = \sec^k x$, this is the same result. It is no coincidence: the two methods are the same substitution, since $u = \sec x = 1/v$.

### Numerically

On $[0, \frac{\pi}{4}]$, where $\sec 0 = 1$ and $\sec \frac{\pi}{4} = \sqrt{2}$:

$$
\int_0^{\pi/4} \tan^5 x \sec^3 x \, dx = F\!\left(\tfrac{\pi}{4}\right) - F(0) = \frac{22\sqrt{2}}{105} - \frac{8}{105} = \frac{22\sqrt{2} - 8}{105} \approx 0.220121,
$$

which agrees with a numerical integration of the original function.

## What to remember

- $\tan^2 = \sec^2 - 1$ comes from $\sin^2 + \cos^2 = 1$ divided by $\cos^2$. It converts **even** powers of $\tan$ into $\sec$, and back.
- $(\sec x)' = \sec x \tan x$ and $(\tan x)' = \sec^2 x$ tell us what to set aside: $\sec x \tan x$ for $u = \sec x$, $\sec^2 x$ for $u = \tan x$.
- Choose the substitution for which what remains is an even power of the *other* function. With an odd power of $\tan$, that is $u = \sec x$.
