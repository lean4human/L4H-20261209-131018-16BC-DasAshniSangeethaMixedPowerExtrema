# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Das–Ashni–Sangeetha Question 5.1 on Nikiforov spectral extrema of graph powers

## Original statement

    For each fixed order $n$, power $k$, and parameter $\alpha$, determine the minimum and maximum of $\lambda_\alpha(G^k)$ over connected graphs $G$ of order $n$, and classify every graph attaining either value. In particular, does the path remain a minimizer for small positive $\alpha$ when $k\ge 3$, and how do the extremizers depend on $\alpha$?
    
    Prove or disprove the following classification. If $P_n$ is the $n$-vertex path, then
    $$\lambda_\alpha(P_n^k)\le \lambda_\alpha(G^k)\le n-1.$$
    The lower bound is attained exactly when $n\le k+1$ or $G\cong P_n$. The upper bound is attained exactly when every pair of vertices has distance at most $k$ in $G$. The path and the complete graph $K_n$ attain the respective bounds. These two classes of extremizers are independent of $\alpha$ throughout $0\le\alpha<1$. When $n\le k+1$, every connected graph of order $n$ attains both bounds.

## Source or original work

    Joyentanuj Das, Anto Jerrin Ashni R, and Sangeetha C, Extremal adjacency and distance spectral radii of graph powers, arXiv:2611.29397v1 (22 November 2026), DOI 10.48550/arXiv.2611.29397. Section 5, Question 5.1, printed p. 17. The graph power is defined in Section 1, pp. 1–2, and the Nikiforov matrix in Section 2.1, p. 3. Corollary 2.4(2) in Section 2.3, p. 4, characterizes complete powers.

## Definitions and assumptions

    The graph $G$ is finite, simple, undirected, and connected, with order $n\ge 1$. The power $k\ge 1$ is an integer and $\alpha$ is real with $0\le\alpha<1$. In $G^k$, distinct vertices are adjacent exactly when their shortest-path distance in $G$ is at most $k$. For a graph $H$, $A(H)$ denotes the adjacency matrix and $\operatorname{Deg}(H)$ the diagonal degree matrix. Write $\lambda_\alpha(H)$ for the largest eigenvalue of the real symmetric matrix $A_\alpha(H)=\alpha\operatorname{Deg}(H)+(1-\alpha)A(H)$.
