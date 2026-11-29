# Equal-degree paths in dense graphs

For a fixed length ℓ ≥ 6, every sufficiently large graph with more than $(1/4+\varepsilon)n^2$ edges contains a simple path of length ℓ whose endpoints have the same degree. This Lean 4 project proves the asymptotic bound of Attwa, Azócar Carvajal, Boyadzhiyska, Pierron and Taraz, the linear error bound for even lengths, and sharpness for odd lengths. [Paper on arXiv](https://arxiv.org/abs/2605.09798)

## Definitions

| Declaration in `ChenMaEqualDegPath` | Meaning |
| --- | --- |
| `HasEqualDegreePath G ℓ` | There exists a walk with duplicate-free vertex sequence, exactly ℓ edges, and distinct endpoints of equal degree in G. |
| `extremalEqualDegreePath ℓ n` | The supremum of the edge counts of graphs on `Fin n` avoiding such a path. The library proves attainment, including at n = 0. |

## Compared theorems

| Declaration | Conclusion |
| --- | --- |
| `asymptotic_upper_bound` | For every ℓ ≥ 6 and ε > 0, every admissible graph of sufficiently large order n has at most $(1/4+\varepsilon)n^2$ edges. |
| `even_length_upper_bound` | If ℓ = 2k and k ≥ 3, every admissible graph satisfies $e(G)\le n^2/4+C_kn$. The proof takes $C_k=2k+6$. |
| `odd_length_lower_bound` | For every odd ℓ and m ≥ 1, $p_\ell(2m+1)\ge m(m+1)$, witnessed by the complete bipartite graph $K_{m,m+1}$. |
| `odd_length_asymptotic_tight` | For every odd ℓ ≥ 7, $p_\ell(n)/n^2\to 1/4$ as n ranges over all natural numbers. |

`extremal_asymptotic_upper_bound` gives the supremum formulation of the first theorem. For even orders `odd_length_lower_all_orders` uses $K_{m-1,m+1}$ on $2m$ vertices. This yields $p_\ell(n)\ge n^2/4-1$ for all n ≥ 2 and odd ℓ.

## The hypothesis in Lemma 2.1(c)

The printed lemma has an infinite family of counterexamples. Take the complete tripartite graph $K_{2,2,r}$ with r ≥ 12. Let B be the first two-vertex part and let x and y form the second. With $t=2$, $k=3$, $D=r$ and $n=r+4$, the degree hypotheses hold. Both vertices of B are adjacent to x and to every vertex z in the large part. Thus xz is a witnessing edge between their neighborhoods.

A simple x–y path can use at most four vertices outside the large independent part. Each visit to the large part occurs between two successive vertices outside it. The path therefore uses at most seven vertices and has length at most six. Part (c) would give length seven. The library verifies this for every r ≥ 12 in `Counterexample.large_vertices_paths_c_counterexample`.

The corrected `large_vertices_paths` retains parts (a) and (b). In part (c), both internal vertices of the three-edge connection must lie outside $B\cup\{x,y\}$. This condition allows the proof to reserve the two vertices when choosing the common neighbors for the rest of the path. All four main theorems have their original hypotheses.

## Proof architecture

1. [LargeVertices.lean](ChenMaEqualDegPath/LargeVertices.lean) constructs paths through high-degree vertices. Each step inserts a common neighbor outside the path built so far and outside the vertices reserved for later steps.
2. [Counting.lean](ChenMaEqualDegPath/Counting.lean) selects a set B of the m highest-degree vertices, with cutoff degree D. Outside the exceptional set, distinct degrees above $n-D+C$ contribute at most the sum of the consecutive excesses from 1 to $2D-n$. The handshaking identity then bounds the number of edges.
3. [UpperBounds.lean](ChenMaEqualDegPath/UpperBounds.lean) applies this estimate directly for even lengths. For odd lengths, if B contains an edge or two high vertices have a three-edge connection through the shared neighbors, the proof fixes this connection before choosing x and y and excludes its internal vertices. Otherwise the vertices X with at least two neighbors in B form an independent set. Double counting gives $mD\le m|X|+n$. The complement of X meets every edge, and all vertices outside B have degree at most D. Together these facts give $e(G)\le n^2/4+mn+n^2/m$. Choosing m as a function of ε and k before taking n large makes the error explicit.
4. [Bipartite.lean](ChenMaEqualDegPath/Bipartite.lean) computes the degrees and edge count of complete bipartite graphs on the prescribed vertex set. A two-coloring shows that every odd walk ends in the opposite part. [Extremal.lean](ChenMaEqualDegPath/Extremal.lean) obtains the limit by combining the all-orders lower bound with the extremal upper bound.

## Verification and provenance

The toolchain is Lean and Mathlib `v4.35.0-rc2`. [Challenge.lean](Challenge.lean) contains the two shared definitions and four comparison statements. Its four `sorry` placeholders belong to the challenge specification. [Solution.lean](Solution.lean) imports the proved library declarations. The original implementation uses the supplied paper's LaTeX and local Mathlib.

The local verification transcript records the build, the four theorem axiom lists, source and metadata checks, Lean kernel replay, and the comparison of all four theorems and both definitions. [Verification transcript](.lake/verification.txt)
