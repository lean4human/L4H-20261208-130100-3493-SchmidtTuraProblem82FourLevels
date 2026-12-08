# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schmidt–Tura Problem 8.2 on minimal signatures of four-level threshold graphs

## Original statement

    For the positive signature $x=(t_1,s_1,t_2,s_2,t_3,s_3,t_4,s_4)$, let $G_x$ be the connected threshold graph with creation sequence $0^{t_1}1^{s_1}0^{t_2}1^{s_2}0^{t_3}1^{s_3}0^{t_4}1^{s_4}$. Write $D(G_x)$ for its real shortest-path distance matrix and $i_+(D(G_x))$ for the number of strictly positive eigenvalues counted with multiplicity.
    
    Determine the complete list $M$ of coordinatewise-minimal positive signatures with $i_+(D(G_x))\ge 2$, including its cardinality. Prove that, for every positive four-level signature $x$, the condition $i_+(D(G_x))\ge 2$ holds if and only if some $r\in M$ satisfies $r_i\le x_i$ for all eight coordinates.

## Source or original work

    Dionatan R. Schmidt and Fernando C. Tura, The inertia of the distance matrix of threshold graphs, arXiv:2612.02794v1 (1 December 2026), DOI 10.48550/arXiv.2612.02794. §8, Problem 8.2, printed and PDF p. 19, h = 4 case. See (1.1) and §2.2 for the graph and its distances.

## Definitions and assumptions

    All run sizes $t_i,s_i$ are positive integers. A $0$ adds a vertex with no edges to earlier vertices, and a $1$ adds a vertex adjacent to every earlier vertex. The first bit is $0$ by convention. The final $1$ guarantees connectivity. A qualifying signature $x$ is minimal if every qualifying $y$ with $y_i\le x_i$ in all eight coordinates equals $x$.
