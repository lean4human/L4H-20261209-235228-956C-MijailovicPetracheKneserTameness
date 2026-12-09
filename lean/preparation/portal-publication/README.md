# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mijailovic–Petrache Question 9.1 on tameness of Kneser graphs

## Original statement

    For positive integers $n,k$ with $2k+1\le n\le 3k-2$, let $K(n,k)$ be the graph of all $k$-element subsets of $\{1,\ldots,n\}$, with adjacency given by disjointness. Classify exactly the parameters for which $K(n,k)$ is tame in the sense of Definition 5.1 at every pair of distinct vertices, including adjacent pairs.
    
    Writing $r=n-2k$, the classification established by the cited TrureTuring formalization is the following necessary and sufficient condition. Let $T(A,B)$ denote tameness at $(A,B)$ in $K(n,k)$. Prove that for every $n,k$ in the stated range,
    $$
    \begin{gathered}
    \bigl(\forall A,B\in V(K(n,k)),\ A\ne B\implies T(A,B)\bigr)\\
    \iff\bigl(r=1\bigr)\lor\bigl(r=2\land k\not\equiv 3\pmod 4\bigr).
    \end{gathered}
    $$

## Source or original work

    Víctor Mijailovic and Mircea Petrache, Lin–Lu–Yau Curvature by Counting: Closed Formulas at Pairs of Vertices, arXiv:2612.06772v1 (2026). §9, printed p. 46, Question 9.1, tameness clause. Definition 5.1 and Lemma 5.2, printed pp. 22–23.

## Definitions and assumptions

    The parameter range implies $k\ge 3$ and $n>2k$. The graph $G=K(n,k)$ is finite, simple, undirected and connected. For distinct vertices $x,y$, write $D=d_G(x,y)$ for their shortest-path distance, $N(x)$ for the neighborhood of $x$, and $d_x=|N(x)|$ for its degree. Section 3 defines the matching layers as follows.
    
    $$
    \begin{aligned}
    \Gamma_y^*(x)&=\{u\in N(x): d_G(u,y)=D\},\\
    \Gamma_y^+(x)&=\{u\in N(x): d_G(u,y)=D+1\},\\
    \Gamma_y^{-1}(x)&=\{u\in\Gamma_y^*(x):\exists w\in\Gamma_x^*(y),\ d_G(u,w)=D-1\},\\
    \Gamma_y^0(x)&=\{u\in\Gamma_y^+(x):\exists w\in\Gamma_x^+(y),\ d_G(u,w)=D\},\\
    \Gamma_y^1(x)&=\{u\in\Gamma_y^+(x)\setminus\Gamma_y^0(x):\\
    &\qquad\exists w\in\Gamma_x^+(y)\setminus\Gamma_x^0(y),\ d_G(u,w)=D+1\}.
    \end{aligned}
    $$
    
    Exchange $x$ and $y$ to define the opposite layers. For $i\in\{-1,0,1\}$ let $B^i(x,y)$ be the bipartite graph with disjoint copies $L_i,R_i$ of $\Gamma_y^i(x),\Gamma_x^i(y)$ as its two sides. Two copies form an edge exactly when their underlying vertices are at distance $D+i$.
    
    Under Definition 4.2, the graph is controlled at $(x,y)$ if for each $i$ there is a nonnegative weight function $\pi_i$ on the edges of $B^i(x,y)$, extended by zero on nonedges, satisfying either of these two sets of marginal conditions.
    
    $$
    \begin{aligned}
    &\forall u\in L_i,\ \sum_{w\in R_i}\pi_i(u,w)=1/d_x,\\
    &\forall w\in R_i,\ \sum_{u\in L_i}\pi_i(u,w)\ge 1/d_y;\\
    \text{or}\quad
    &\forall w\in R_i,\ \sum_{u\in L_i}\pi_i(u,w)=1/d_y,\\
    &\forall u\in L_i,\ \sum_{w\in R_i}\pi_i(u,w)\ge 1/d_x.
    \end{aligned}
    $$
    
    Definition 5.1 requires controlledness at $(x,y)$, equality $|\Gamma_y^i(x)|=|\Gamma_x^i(y)|$ for each $i\in\{-1,0,1\}$, and $d_x=d_y$. By Lemma 5.2 this is equivalent to $d_x=d_y$ and a perfect matching in each of the three bipartite graphs. This equivalent formulation defines the Lean target.
