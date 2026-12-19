# The Wronskian, and how to find it

A piece of mathematics often has three parts:

1. **finding it** in the first place,
2. **proving** that it is correct,
3. **using** it.

Textbooks are good at the last two. The first is often missing, and the result seems to fall from the sky. The Wronskian is a typical case. For two functions, it is

$$
W = y_1 y_2' - y_2 y_1',
$$

and it comes with a recipe for solving $y'' + p\,y' + q\,y = f$: replace the constants by functions, *impose* the condition $c_1' y_1 + c_2' y_2 = 0$, solve a system, integrate. It is easy to apply and easy to check. But who would think of this expression, and why are we allowed to impose that condition?

This page starts with the finding. It is not a historical account: it is a path that someone who knows neither the Wronskian nor the recipe could follow, where each step answers a question raised by the previous one.

Throughout, $p$, $q$, $f$ are continuous on an interval $I$, and we use one fact without proving it: for any $x_0 \in I$, the equation has exactly one solution on $I$ with given values of $y(x_0)$ and $y'(x_0)$ (see [existence and uniqueness](foundations/differential-equations.md#existence-uniqueness)).

## Finding it

### Question 1: do I have all the solutions?

Start without a right-hand side:

\begin{equation}
y'' + p\,y' + q\,y = 0. \label{eq:hom}
\end{equation}

Suppose that, by luck or by guessing, we have two solutions $y_1$ and $y_2$. The equation is linear, so every $c_1 y_1 + c_2 y_2$ is also a solution. Are there others?

A solution is determined by its value and its slope at one point $x_0$. So the question becomes: can $c_1 y_1 + c_2 y_2$ reach *every* value $a$ and *every* slope $b$ at $x_0$?

$$
\begin{aligned}
c_1\, y_1(x_0) + c_2\, y_2(x_0) &= a \\
c_1\, y_1'(x_0) + c_2\, y_2'(x_0) &= b
\end{aligned}
$$

There is nothing to invent here: these are two linear equations with two unknowns, so we solve them. To eliminate $c_1$, multiply the second by $y_1(x_0)$, the first by $y_1'(x_0)$, and subtract:

$$
c_2 \, \bigl( y_1 y_2' - y_2 y_1' \bigr)(x_0) = b\, y_1(x_0) - a\, y_1'(x_0).
$$

Eliminating $c_2$ instead puts the same factor in front of $c_1$. Everything depends on whether this factor is zero, so it deserves a name:

$$
W = y_1 y_2' - y_2 y_1' = \begin{vmatrix} y_1 & y_2 \\ y_1' & y_2' \end{vmatrix}.
$$

We did not look for the Wronskian. **It is what we have to divide by.**

### Question 2: does the choice of $x_0$ matter?

The point $x_0$ was arbitrary, yet $W$ depends on it. Could $y_1, y_2$ be enough at one point and not at another? That would be strange, because the set of solutions has nothing to do with the point we look from. So $W$ should not vanish at some points only.

To see how a quantity varies, differentiate it:

$$
W' = y_1' y_2' + y_1 y_2'' - y_2' y_1' - y_2 y_1'' = y_1 y_2'' - y_2 y_1''.
$$

The first derivatives cancel. We know the second derivatives from $\eqref{eq:hom}$, so substitute them:

$$
W' = y_1(-p\,y_2' - q\,y_2) - y_2(-p\,y_1' - q\,y_1) = -p\,(y_1 y_2' - y_2 y_1').
$$

The terms in $q$ cancel too, and what remains is $W$ itself:

\begin{equation}
W' = -p\,W, \qquad\text{so}\qquad W(x) = W(x_0)\, \exp\left(-\int_{x_0}^{x} p(t)\,dt\right). \label{eq:abel}
\end{equation}

An exponential is never zero, so the suspicion was right: $W$ is zero everywhere or nowhere.

We also get something we did not ask for. **We know $W$, up to a constant, without knowing any solution.** This is worth exploiting.

!!! tip "Another way in"

    We could have met $W$ without any question about initial conditions. Write the equation for $y_1$ and for $y_2$, and try to eliminate something. The coefficient $q$ goes away if we multiply the second equation by $y_1$, the first by $y_2$, and subtract:

    $$
    (y_1 y_2'' - y_2 y_1'') + p\,(y_1 y_2' - y_2 y_1') = 0.
    $$

    Then we notice that the first bracket is the derivative of the second. When two natural paths lead to the same expression, it is probably an important one.

### Question 3: can one solution give me another?

Suppose we know only $y_1$. We also know $W$ from $\eqref{eq:abel}$, taking the constant to be $1$ for instance. Then $y_1 y_2' - y_2 y_1' = W$ is a relation in which only $y_2$ is unknown, and it is of *first* order.

Better still, the left-hand side looks familiar: it is the numerator in the derivative of a quotient. Dividing by $y_1^2$, wherever $y_1 \neq 0$,

\begin{equation}
\left(\frac{y_2}{y_1}\right)' = \frac{W}{y_1^2}, \qquad\text{so}\qquad y_2 = y_1 \int \frac{W}{y_1^2}\,dx. \label{eq:second}
\end{equation}

One solution is enough to get all of them.

This also gives $W$ a meaning: it measures how the ratio $y_2 / y_1$ changes. $W = 0$ says that the ratio is constant, in other words that $y_2$ is just $y_1$ again, up to a factor.

### Question 4: what if there is a right-hand side?

Now let $u$ be a solution of

\begin{equation}
y'' + p\,y' + q\,y = f. \label{eq:full}
\end{equation}

We know the solutions of $\eqref{eq:hom}$ very well and would like to use them to describe $u$. Of course $u$ is not of the form $c_1 y_1 + c_2 y_2$ with constants.

But go back to question 1. If $W \neq 0$, then at a given point, **any** value and **any** slope can be reached with $y_1$ and $y_2$. This has nothing to do with $u$ solving one equation or another. So at each point $x$, there are numbers $c_1(x)$ and $c_2(x)$, and only one choice of them, such that

\begin{equation}
\begin{aligned}
u(x) &= c_1(x)\, y_1(x) + c_2(x)\, y_2(x) \\
u'(x) &= c_1(x)\, y_1'(x) + c_2(x)\, y_2'(x).
\end{aligned} \label{eq:coords}
\end{equation}

The "constants" become functions simply because the answer depends on the point where we ask. Think of $f$ as a force. At time $x$, the pair $(c_1(x), c_2(x))$ tells us which free motion the system would follow if the force were switched off at that instant. Without a force, the system stays on the same free motion, and $c_1, c_2$ are constant. With a force, it keeps drifting from one free motion to another. So the natural question is: **how fast do $c_1$ and $c_2$ change?**

Differentiate the first line of $\eqref{eq:coords}$:

$$
u' = c_1 y_1' + c_2 y_2' + \bigl( c_1' y_1 + c_2' y_2 \bigr).
$$

Compare with the second line. The bracket has to be zero:

$$
c_1' y_1 + c_2' y_2 = 0.
$$

This is the mysterious condition of the recipe. **It is not a trick, nor an arbitrary choice that happens to simplify the computation**: it says that the two lines of $\eqref{eq:coords}$ are about the same function $u$.

Now differentiate the second line of $\eqref{eq:coords}$, and put everything in $\eqref{eq:full}$:

$$
u'' + p\,u' + q\,u
= c_1 \underbrace{(y_1'' + p\,y_1' + q\,y_1)}_{0}
+ c_2 \underbrace{(y_2'' + p\,y_2' + q\,y_2)}_{0}
+ c_1' y_1' + c_2' y_2'.
$$

This must equal $f$, so

\begin{equation}
\begin{aligned}
c_1'\, y_1 + c_2'\, y_2 &= 0 \\
c_1'\, y_1' + c_2'\, y_2' &= f.
\end{aligned} \label{eq:system}
\end{equation}

It is the system of question 1 again, with $a = 0$ and $b = f$. We already solved it, and we already know what to divide by:

\begin{equation}
c_1' = -\frac{y_2\, f}{W}, \qquad c_2' = \frac{y_1\, f}{W}. \label{eq:cprime}
\end{equation}

Two integrals finish the job. This is the method of **variation of parameters**.

### Question 5: can I see it without computing?

The system $\eqref{eq:system}$ reads: during a short time $ds$, the force does not change the position (first line, $0$), but changes the velocity by $f(s)\,ds$ (second line). It is a kick.

So here is a second way to find the method: cut the force into tiny kicks, follow the effect of each one, and add them up.

A kick of size $1$ at time $s$, given to a system at rest, starts a free motion with value $0$ and slope $1$ at $s$. By question 1 with $a = 0$ and $b = 1$, this motion is

$$
G(x, s) = \frac{y_1(s)\, y_2(x) - y_2(s)\, y_1(x)}{W(s)}.
$$

The force gives a kick of size $f(s)\,ds$ at each time $s$. The equation is linear, so the effects add up:

\begin{equation}
u(x) = \int_{x_0}^{x} G(x, s)\, f(s)\, ds. \label{eq:green}
\end{equation}

Expanding $G$ gives back exactly the integrals of $\eqref{eq:cprime}$. The function $G$ is called a *Green's function*, and $W(s)$ is in the denominator because it converts "value $0$, slope $1$" into coordinates on $y_1$ and $y_2$.

## Proving it

Once the result is found, the proof can be short, and it can forget how we got there. This is why reading proofs is often not enough to understand where ideas come from.

!!! abstract "Theorem"

    Let $p, q, f$ be continuous on $I$, let $x_0 \in I$, let $y_1, y_2$ be solutions of $y'' + p\,y' + q\,y = 0$ on $I$, and let $W = y_1 y_2' - y_2 y_1'$.

    1. $W(x) = W(x_0) \exp\left(-\int_{x_0}^{x} p\right)$. In particular, $W$ is zero everywhere or nowhere on $I$.
    2. $y_1, y_2$ are linearly independent if and only if $W \neq 0$. In that case, the solutions of $y'' + p\,y' + q\,y = 0$ are exactly the functions $c_1 y_1 + c_2 y_2$ with $c_1, c_2$ constant.
    3. If $W \neq 0$, then

        $$
        u(x) = -y_1(x) \int_{x_0}^{x} \frac{y_2 f}{W} + y_2(x) \int_{x_0}^{x} \frac{y_1 f}{W}
        $$

        is the solution of $y'' + p\,y' + q\,y = f$ such that $u(x_0) = u'(x_0) = 0$.

??? note "Proof"

    **1.** We have $W' = y_1 y_2'' - y_2 y_1'' = -p\,W$. Therefore $W \exp\left(\int_{x_0}^{x} p\right)$ has a zero derivative, so it is [constant](foundations/derivatives.md#zero-derivative), equal to $W(x_0)$.

    **2.** If $y_1, y_2$ are linearly dependent, one is a multiple of the other, and $W = 0$.

    Conversely, if $W = 0$, then at $x_0$ the columns $(y_1, y_1')$ and $(y_2, y_2')$ are linearly dependent: there are constants $(c_1, c_2) \neq (0, 0)$ such that $y = c_1 y_1 + c_2 y_2$ satisfies $y(x_0) = y'(x_0) = 0$. The zero function is a solution with the same initial values, so by uniqueness $y = 0$ on $I$, and $y_1, y_2$ are linearly dependent.

    Suppose now that $W \neq 0$, and let $y$ be any solution. The system

    $$
    c_1 y_1(x_0) + c_2 y_2(x_0) = y(x_0), \qquad c_1 y_1'(x_0) + c_2 y_2'(x_0) = y'(x_0)
    $$

    has determinant $W(x_0) \neq 0$, so it has a solution $(c_1, c_2)$. Then $y$ and $c_1 y_1 + c_2 y_2$ are two solutions with the same initial values, so they are equal.

    **3.** Let $c_1 = -\int_{x_0}^{x} \frac{y_2 f}{W}$ and $c_2 = \int_{x_0}^{x} \frac{y_1 f}{W}$, so that $u = c_1 y_1 + c_2 y_2$. Then

    $$
    c_1' y_1 + c_2' y_2 = \frac{-y_2 y_1 + y_1 y_2}{W} f = 0,
    \qquad
    c_1' y_1' + c_2' y_2' = \frac{-y_2 y_1' + y_1 y_2'}{W} f = f.
    $$

    The first equality gives $u' = c_1 y_1' + c_2 y_2'$, and the second then gives $u'' = c_1 y_1'' + c_2 y_2'' + f$. Hence $u'' + p\,u' + q\,u = f$. Finally $c_1(x_0) = c_2(x_0) = 0$, so $u(x_0) = u'(x_0) = 0$. $\blacksquare$

Compare part 3 of the proof with question 4. The computations are nearly the same, but run backwards: the proof *starts* from the integrals that we worked to reach.

## Using it

1. **Divide** by the coefficient of $y''$, so that the equation reads $y'' + p\,y' + q\,y = f$. Forgetting this gives a wrong $f$.
2. **Find** $y_1$ and $y_2$. If you have only one, $\eqref{eq:second}$ gives the other.
3. **Compute** $W = y_1 y_2' - y_2 y_1'$.
4. **Integrate** $c_1' = -y_2 f / W$ and $c_2' = y_1 f / W$.
5. **Conclude**: $y = c_1 y_1 + c_2 y_2$. The integration constants give all the solutions.

### A right-hand side that cannot be guessed

Solve $y'' + y = \dfrac{1}{\cos x}$ on $\left(-\frac{\pi}{2}, \frac{\pi}{2}\right)$.

Here $y_1 = \cos x$, $y_2 = \sin x$, and $W = \cos^2 x + \sin^2 x = 1$. It is constant, as expected since $p = 0$. Then

$$
c_1' = -\frac{\sin x}{\cos x}, \qquad c_2' = \frac{\cos x}{\cos x} = 1,
$$

so $c_1 = \ln(\cos x) + A$ and $c_2 = x + B$, and the solutions are

$$
y = A \cos x + B \sin x + \cos x \, \ln(\cos x) + x \sin x.
$$

### A second solution from the first

Solve $x^2 y'' - 3x\,y' + 4y = 0$ for $x > 0$.

Trying powers of $x$ gives $y_1 = x^2$, and no other power works. Dividing by $x^2$, we read $p = -\dfrac{3}{x}$, so $\eqref{eq:abel}$ gives, up to a constant,

$$
W = \exp\left(\int \frac{3}{x}\,dx\right) = x^3.
$$

Then $\eqref{eq:second}$ gives

$$
y_2 = x^2 \int \frac{x^3}{x^4}\,dx = x^2 \ln x.
$$

The logarithm that textbooks tell us to try in this case is not a guess: it is the integral of $\dfrac{1}{x}$.

### A trap

The statement "$W = 0$ everywhere implies linearly dependent" holds for solutions of a *same* equation $\eqref{eq:hom}$, not for any two functions. On $\R$, the functions $x^2$ and $x\abs{x}$ have $W = 0$ everywhere, yet neither is a multiple of the other.

The proof shows where it breaks: we used uniqueness of solutions. Question 3 shows it as well: the ratio $y_2/y_1$ is constant *wherever $y_1 \neq 0$*, and here it jumps from $-1$ to $1$ across the zero of $y_1$.

## Going further: order $n$

A good sign that we found the right idea, and not a lucky trick, is that it extends without new ideas.

For $y^{(n)} + a_{n-1}\,y^{(n-1)} + \dots + a_0\,y = f$, a solution is determined by $n$ numbers at a point: $y, y', \dots, y^{(n-1)}$. Question 1 becomes a system of $n$ equations with $n$ unknowns, and what we divide by is its determinant:

$$
W = \begin{vmatrix}
y_1 & \cdots & y_n \\
y_1' & \cdots & y_n' \\
\vdots & & \vdots \\
y_1^{(n-1)} & \cdots & y_n^{(n-1)}
\end{vmatrix},
\qquad W' = -a_{n-1}\, W.
$$

Question 4 becomes: $n - 1$ conditions saying that $y, y', \dots, y^{(n-2)}$ receive no kick, and one saying that $y^{(n-1)}$ receives the kick $f$:

$$
\sum_{i=1}^{n} c_i'\, y_i^{(k)} = 0 \quad (0 \le k \le n-2), \qquad \sum_{i=1}^{n} c_i'\, y_i^{(n-1)} = f.
$$

## What to remember about finding

None of the steps required a stroke of genius. They used a few habits that work elsewhere too:

| Habit | Here |
| ----- | ---- |
| Ask whether you have everything | Are there other solutions than $c_1 y_1 + c_2 y_2$? |
| Name what you divide by | $W$ |
| If a quantity depends on an arbitrary choice, see how it varies | $W' = -p\,W$ |
| Exploit what you get for free | $W$ is known before the solutions, so $y_1$ gives $y_2$ |
| Describe the unknown in terms of the known, point by point | $c_1(x)$, $c_2(x)$ |
| Look for a second path to the same result | Adding up kicks |

The three parts also help one another. Finding explains why the formula has this shape, proving tells exactly when it holds, and using it shows why it was worth the trouble. If you forget the recipe, the proof will not help much to recover it, but the questions will.
