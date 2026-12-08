# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Arizmendi–Arizmendi’s question on vertex energy and the Shapley value

## Original statement

    Let \(G=(V,E)\) be a finite simple undirected graph and let \(A(H)\) denote the adjacency matrix of a graph \(H\). Put \(n=|V|\) and \(|A(H)|=(A(H)^{\mathsf T}A(H))^{1/2}\), using the positive semidefinite square root. Define the energy of a vertex \(i\) and the worth of a coalition \(S\subseteq V\) by
    \[
    \mathcal E_G(i)=|A(G)|_{ii},\qquad w_G(S)=\operatorname{tr}|A(G[S])|,
    \]
    where \(G[S]\) is the induced subgraph on \(S\). The trace equals the sum of absolute adjacency eigenvalues counted with multiplicity. The Shapley value at \(i\) is
    \[
    \phi_i(w_G)=\sum_{S\subseteq V\setminus\{i\}}\frac{|S|!\,(n-|S|-1)!}{n!}\bigl(w_G(S\cup\{i\})-w_G(S)\bigr).
    \]
    Does \(\mathcal E_G(i)=\phi_i(w_G)\) hold for every such graph \(G\) and every vertex \(i\in V\)?

## Source or original work

    Gerardo Arizmendi and Octavio Arizmendi, The graph energy game, arXiv:2012.14114v2, §3.2, pp. 7–8. The unnumbered question precedes Theorem 3.8. Example 3.9 on p. 8 answers it.

## Definitions and assumptions

    The graph is finite, simple and undirected. The Shapley sum includes every predecessor coalition, including the empty coalition. The question uses ordinary graph energy, corresponding to \(p=1\).
