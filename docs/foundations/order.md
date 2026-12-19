# Fixed points of increasing maps

Facts about increasing maps that other pages use without proof. Each one is proved here from the starting point below.

## Starting point {#starting-point}

!!! info "Admitted: completeness of $[0, 1]$"

    Every non-empty subset $S$ of $[0, 1]$ has a greatest lower bound $\inf S$ and a least upper bound $\sup S$, both in $[0, 1]$. That is: $\inf S \le x$ for every $x \in S$, and every number $\ell$ with $\ell \le x$ for all $x \in S$ satisfies $\ell \le \inf S$; symmetrically for $\sup S$.

A map $F : [0, 1] \to [0, 1]$ is **increasing** if $x \le y$ implies $F(x) \le F(y)$. A **fixed point** of $F$ is an $x$ with $F(x) = x$.

## Least and greatest fixed points {#knaster-tarski}

!!! abstract "Theorem (Knaster–Tarski on $[0, 1]$)"

    An increasing map $F : [0, 1] \to [0, 1]$ has a least fixed point $x_-$ and a greatest fixed point $x_+$: every fixed point $x$ satisfies $x_- \le x \le x_+$.

The map need not be continuous: it may jump.

??? note "Proof"

    Let $P = \{x \in [0, 1] : F(x) \le x\}$. It is not empty, since $F(1) \le 1$. Let $x_- = \inf P$.

    For every $x \in P$, we have $x_- \le x$, so $F(x_-) \le F(x) \le x$ because $F$ is increasing. So $F(x_-)$ is a lower bound of $P$, and therefore $F(x_-) \le x_-$.

    Applying $F$ to this inequality gives $F(F(x_-)) \le F(x_-)$, which says that $F(x_-) \in P$. So $x_- \le F(x_-)$. With the previous inequality, $F(x_-) = x_-$.

    Every fixed point $x$ satisfies $F(x) \le x$, so it lies in $P$, and $x_- \le x$.

    For $x_+$, apply the same argument to $Q = \{x \in [0, 1] : x \le F(x)\}$, which contains $0$, and $x_+ = \sup Q$, with all inequalities reversed. $\blacksquare$

## Staying on one side of a fixed point {#stay-above}

!!! abstract "Theorem"

    Let $F : [0, 1] \to [0, 1]$ be increasing and let $x^*$ be a fixed point. Let $x_0 \in [0, 1]$ and $x_{k+1} = F(x_k)$.

    - If $x_0 \ge x^*$, then $x_k \ge x^*$ for every $k$.
    - If $x_0 \le x^*$, then $x_k \le x^*$ for every $k$.

??? note "Proof"

    By induction on $k$. It holds for $k = 0$. If $x_k \ge x^*$, then $x_{k+1} = F(x_k) \ge F(x^*) = x^*$ because $F$ is increasing. The second statement is the same with the inequalities reversed. $\blacksquare$

In particular, starting at or above the greatest fixed point, the sequence never goes below it; starting at or below the least one, it never goes above it.

## Comparing the fixed points of two maps {#compare}

!!! abstract "Theorem"

    Let $F, G : [0, 1] \to [0, 1]$ be increasing, with $F(x) \le G(x)$ for every $x$. Then the least fixed point of $F$ is at most the least fixed point of $G$, and the greatest fixed point of $F$ is at most the greatest fixed point of $G$.

??? note "Proof"

    By the proof of the [Knaster–Tarski theorem](#knaster-tarski), the least fixed point of $F$ is $\inf P_F$, where $P_F = \{x : F(x) \le x\}$, and likewise for $G$. If $G(x) \le x$, then $F(x) \le G(x) \le x$: so $P_G \subseteq P_F$. Then $\inf P_F$ is a lower bound of $P_G$, so $\inf P_F \le \inf P_G$.

    The greatest fixed point of $F$ is $\sup Q_F$, where $Q_F = \{x : x \le F(x)\}$. If $x \le F(x)$, then $x \le G(x)$: so $Q_F \subseteq Q_G$. Then $\sup Q_G$ is an upper bound of $Q_F$, so $\sup Q_F \le \sup Q_G$. $\blacksquare$

So lowering an increasing map lowers both its least and its greatest fixed point.
