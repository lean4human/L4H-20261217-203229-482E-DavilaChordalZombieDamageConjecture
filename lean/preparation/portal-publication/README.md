# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Davila’s chordal zombie damage conjecture

## Original statement

    For every finite, nonempty, connected chordal simple graph $G$, Davila conjectured
    $$
    \operatorname{dmg}(G)=\operatorname{zdmg}(G)\le \left\lfloor\frac{\gamma_c(G)}{2}\right\rfloor.
    $$
    He also asserted that the coefficient $1/2$ is sharp. The paper exhibits paths attaining the bound, and even-order paths with at least four vertices attain $\operatorname{dmg}(G)=\operatorname{zdmg}(G)=\gamma_c(G)/2$ with $\gamma_c(G)>0$.

## Source or original work

    Randy Davila, *The Zombie Damage Number of a Graph*, arXiv:2607.16382v1 (17 July 2026), §7, Conjecture 21, p. 12, with the sharpness discussion on p. 13. Graph conventions and game rules appear in §2, including Definition 1.

## Definitions and assumptions

    A chordal graph has no induced cycle of length four or more. A connected dominating set is a set $S$ whose induced subgraph is connected and whose closed neighborhoods cover $V(G)$. The connected domination number $\gamma_c(G)$ is the minimum cardinality of such a set. The quantifier includes the one-vertex graph and graphs of damage zero.
    
    Both games have one pursuer, one evader, and perfect information. The pursuer chooses a starting vertex first, and the evader chooses a starting vertex after seeing it. Both players can use the full history. The evader is the robber in the ordinary game and the survivor in the zombie game. In each round the pursuer moves first. If that move ends at the evader’s vertex, capture ends the game before the evader’s turn. In the ordinary game the cop can move to a neighbor or pass. In the zombie game, at distinct vertices $z$ and $s$, the zombie must move to a neighbor $z'$ with $d_G(z',s)=d_G(z,s)-1$ and may choose any such neighbor. In either game the evader can move to a neighbor or pass. Coincident starting vertices allow capture before any damage.
    
    A vertex is damaged when the evader survives the pursuer’s move and completes a legal move from that vertex, with a pass counting as a move. The score is the number of distinct damaged vertices over the whole play, including infinite play. Each damage number is the least $k$ for which some legal pursuer strategy guarantees score at most $k$ against every legal evader strategy.
