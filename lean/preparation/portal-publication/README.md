# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the Axial Radical Contain Every Skeletal Quadratic Ideal?

## Original statement

    Define the skeletal subspace and the axial radical relative to the chosen generating set $X$ by
    $$
    Z(A;X)=\bigcap_{a\in X}\;\bigoplus_{\lambda\in S\setminus\{1\}} A_\lambda(a),
    \qquad
    R(A;X)=\text{the largest ideal of }A\text{ contained in } Z(A;X).
    $$
    A subspace $Q\subseteq A$ is skeletal if $Q\subseteq Z(A;X)$. It is a quadratic ideal if
    $$
    U_{x,y}(z)=x(yz)+y(xz)-(xy)z\in Q
    \qquad\text{for every }x,y\in Q\text{ and every }z\in A.
    $$
    Does the inclusion $Q\subseteq R(A;X)$ hold for every skeletal quadratic ideal $Q$ in every such axial algebra with its chosen generating set?

## Source or original work

    Louis Halle Rowen, The Axial Radical, arXiv preprint, 2026. Section Five, Question Five point One, item Five, printed page Thirteen.

## Definitions and assumptions

    Let $F$ be a field in which $2$ is invertible. Let $A$ be a faithful commutative $F$-algebra whose multiplication may be nonassociative. Fix a finite set $S\subseteq F$ containing $0$ and $1$ such that the difference of any two distinct elements of $S$ is invertible. Let $X$ be a countable set of axes that generates $A$ as an $F$-algebra. For each $a\in X$, an axis is a nonzero idempotent whose left multiplication operator $L_a(z)=az$ satisfies $\prod_{\lambda\in S}(L_a-\lambda\,\mathrm{id}_A)=0$. Write $A_\lambda(a)=\{z\in A:az=\lambda z\}$.
