# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Baricz–Ponnusamy–Vuorinen Question Two on a modified Bessel derivative ratio

## Original statement

    Let $K_\nu$ be the modified Bessel function of the second kind, given for positive arguments by
    $$
    K_\nu(u)=\int_0^\infty \exp(-u\cosh t)\cosh(\nu t)\,dt.
    $$
    For each real order with $|\nu|<1$, what is the monotonicity of
    $$
    F_\nu(u)=\frac{K_\nu'(u)}{K_\nu(u)^2}
    $$
    on $(0,\infty)$? The prime denotes differentiation with respect to $u$.
    
    The formal target is to prove that for each such order there is a unique $c_\nu>0$ such that $F_\nu$ is strictly increasing on $(0,c_\nu]$ and strictly decreasing on $[c_\nu,\infty)$.

## Source or original work

    Árpád Baricz, Saminathan Ponnusamy, and Matti Vuorinen, Functional inequalities for modified Bessel functions, Expositiones Mathematicae, 2011. Section Five, Question Two, on printed page twelve of the second arXiv version.

## Definitions and assumptions

    The order $\nu$ is real and satisfies $|\nu|<1$, including $\nu=0$. The independent variable ranges over all $u>0$.
