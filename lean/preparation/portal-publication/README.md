# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    One and two particle spectral gaps for the symmetric inclusion process on caterpillars

## Original statement

    For the symmetric inclusion process on every finite caterpillar tree $T$ with at least two vertices, every choice of positive edge conductances $c$ and positive site weights $\alpha$ satisfies $\mathrm{gap}_2(T,\alpha)=\mathrm{gap}_1(T,\alpha)$.

## Source or original work

    Yitzchak Shmalo poses Conjecture 4 on page 3 of his paper on caterpillars and the symmetric inclusion process. His Corollary 3 proves equality along each fixed positive direction at sufficiently small scale. Remark 5 covers stars with equal conductances. Proposition 11 reduces the general question to combs.

## Definitions and assumptions

    A caterpillar has a path, possibly a single vertex, to which every vertex off the path is attached as a leaf. The conductance satisfies $c_{xy}=c_{yx}>0$ on edges and vanishes elsewhere. For $k\in\{1,2\}$ the state consists of nonnegative integer occupations $\eta_x$ with $\sum_x\eta_x=k$. The transition moving one particle from $x$ to a neighbor $y$ has total rate $c_{xy}\eta_x(\alpha_y+\eta_y)$. Multiple occupancy is allowed. With the same conductances for both processes, $\mathrm{gap}_k$ denotes the smallest strictly positive eigenvalue of the negative generator.
