# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Spectral disk conjecture for purely dissipative generators scaled by the sum of jump rates

## Original statement

    On the complex matrix space $M_N(\mathbb C)$, define the purely dissipative GKLS generator by
    $$
    \mathcal L(X)=\sum_{k=1}^{m}\gamma_k
    \left(L_k X L_k^\dagger-\frac{1}{2}\left(L_k^\dagger L_k X+X L_k^\dagger L_k\right)\right).
    $$
    
    The conjecture asserts that the spectrum of $\mathcal L/\nu_{\mathrm{q},1}$ lies in the closed disk of radius one centered at minus one. In eigenpair form, for every $\lambda\in\mathbb C$ and every nonzero $X\in M_N(\mathbb C)$ satisfying $\mathcal L(X)=\lambda X$, the assertion is
    $$
    \left|1+\frac{\lambda}{\nu_{\mathrm{q},1}}\right|\le 1.
    $$

## Source or original work

    Dariusz Chruściński, Sergey Denisov, Wojciech Tarnowski, and Karol Życzkowski. Spectral Delineation of Markov Generators: Classical vs Quantum. arXiv:2504.07903v1 (2025). Section Four, page fourteen, Conjecture One, using the canonical form and scale in Equations Fifty-Eight and Fifty-Nine. The closed-disk inequality is given on page thirteen in Equation Fifty-Six.

## Definitions and assumptions

    Let $N$ be a positive integer and $m$ a nonnegative integer. For each $1\le k\le m$, let $\gamma_k\ge 0$ be a real rate and $L_k\in M_N(\mathbb C)$ a jump matrix. Require $\operatorname{Tr}(L_k)=0$ for every $k$ and $\operatorname{Tr}(L_j^\dagger L_k)=\delta_{jk}$ for all $j,k$, where $\delta_{jk}$ is the Kronecker delta and $\dagger$ denotes conjugate transpose. Set $\nu_{\mathrm{q},1}=\sum_{k=1}^{m}\gamma_k$ and assume $\nu_{\mathrm{q},1}>0$.
