# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The separation number conjecture for the complete graph on four vertices

## Original statement

    Prove or refute the following formula for the separation number of the complete graph $K_4$ for every pair of list sizes and demands specified below.
    
    $$
    \operatorname{sep}(K_4,a,b)=
    \begin{cases}
    \left\lfloor \dfrac{2(a-b)}{3}\right\rfloor, & b\le a<2b,\\[4pt]
    \left\lceil \dfrac{4a-6b-1}{3}\right\rceil, & 2b\le a<3b,\\[4pt]
    2a-4b, & 3b\le a<4b,\\[2pt]
    a, & a\ge 4b.
    \end{cases}
    $$
    
    The authors identify $2b\le a<3b$ as the range that remains to be verified. To prove an exact value, show that every list assignment with pairwise intersections bounded by the stated value admits the required coloring, and that no larger bound up to $a$ has this property.

## Source or original work

    Jean-Christophe Godin, Rémi Grisot, Olivier Togni. On List Coloring with Separation of the Complete Graph and Set System Intersections. arXiv preprint, September 2022. Section Four, Conjecture Twenty-five and the paragraph immediately preceding it, printed page Fifteen.

## Definitions and assumptions

    Let $a,b$ be integers with $0\le b\le a$. A list assignment $L$ gives each vertex $v$ of $K_4$ a finite set $L(v)$ of exactly $a$ integers. For $0\le c\le a$, it is $c$-separating if $|L(u)\cap L(v)|\le c$ for all distinct vertices $u,v$. An $(L,b)$-coloring chooses sets $\varphi(v)\subseteq L(v)$ with $|\varphi(v)|=b$ such that $\varphi(u)\cap\varphi(v)=\varnothing$ for every pair of distinct vertices. The separation number $\operatorname{sep}(K_4,a,b)$ is the greatest integer $c$ in the indicated range for which every $c$-separating list assignment admits such a coloring.
