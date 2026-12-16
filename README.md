# Disjoint scattered candidate sets with ordered tournament scores

## Original statement

If a tournament has at least $13\sum_i h_i$ vertices for given positive sizes $h_i$, it has disjoint scattered sets of sizes $h_i$ supported by weightings $p_i$. At each vertex the sum of the scaled weights $12h_i p_i$ is at most one, and the earlier weighting scores every candidate in its own set at least as high as any later candidate.

## Source or original work

Ai, Shi and Yuster state the result and give its context in the cited edition.

## Definitions and assumptions

Vertex sets are finite, and weights and capacities are real-valued. The ordered tournament, capacity, and candidate conditions are those stated at the cited locator.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Subdivided acyclic digraphs have linear oriented Ramsey numbers

https://arxiv.org/pdf/2612.22807v1

File SHA-256: 484dcde89600e6d0ef464a5fce612385cf99e00fb916ecfb420e864c913d3c17

Section 3, Lemma 3.3

Let $h_{1},h_{2},\ldots,h_{n}$ be positive integers and let $L_{i}=12h_{i}$ for every $i\in[n]$. Suppose that $|V|\geq 13\sum_{i=1}^{n}h_{i}$. Then there exist weightings $p_{1},p_{2},\ldots,p_{n}$ of $T$ and pairwise disjoint sets $S_{1},S_{2},\ldots,S_{n}\subseteq V$ such that $|S_{i}|=h_{i}$ and $S_{i}\subseteq\operatorname{supp}(p_{i})$ for every $i\in[n]$, and the following hold. For every $z\in V$, we have $\sum_{i=1}^{n}L_{i}\,p_{i}(z)\leq 1$. In particular, $p_{i}(z)\leq 1/L_{i}$ for every $i\in[n]$ and every $z\in V$. If $1\leq i<j\leq n$, $x\in S_{i}$ and $y\in S_{j}$, then $\sigma_{p_{i}}(x)\geq\sigma_{p_{i}}(y)$. For every $i\in[n]$, the set $S_{i}$ is $(p_{i},L_{i})$-scattered.
