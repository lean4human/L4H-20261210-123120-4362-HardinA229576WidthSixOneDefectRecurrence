# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A229576: recurrence for one-defect four-colourings of width 6

## Original statement

    Prove the empirical recurrence in OEIS A229576 for the canonical four-colouring counts defined below. For every natural number $n>7$,
    $$a(n)=6a(n-1)-13a(n-2)+12a(n-3)-4a(n-4).$$
    The equality is in $\mathbb{Z}$.

## Source or original work

    R. H. Hardin, OEIS A229576 (entry dated 26 September 2013), A229576, NAME and OFFSET (1,1), FORMULA, first line (the empirical recurrence for n>7).

## Definitions and assumptions

    For positive integers $n,k$, let $T(n,k)$ count arrays $f:\{0,\ldots,n-1\}\times\{0,\ldots,k-1\}\to\{0,1,2,3\}$. Join each pair of horizontally, vertically, diagonally or antidiagonally neighbouring cells by one undirected edge, with free boundaries. Count exactly those arrays with precisely one edge whose two cells have equal colours. Introduce colours in row-major order: whenever a cell has colour $b$, every colour $0\le c<b$ must have appeared in a strictly earlier cell of that order. Set $a(n)=T(n,6)$. The OEIS offset is $1$.
