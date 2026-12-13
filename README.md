# Domination in Perforated and Recursive Graphs

Timur Bakhodirkhodzhaev · [ORCID](https://orcid.org/0009-0009-0068-8582) · Manuscript revision: 13 December 2026 · 3.0.1 · [DOI](https://doi.org/10.5281/zenodo.25151795)

[Full article](Article.en.pdf) · [LaTeX source](Article.en.tex) · [Source repository](https://github.com/TimurAutomation/recursive-perforated-graphs)

## Abstract

We investigate the minimum cardinalities of dominating sets and independent dominating sets in two families of finite grid graphs. In the first family, each occupied cell of an arbitrary finite square-grid mask is replaced by an eight-vertex cycle, with adjacency inherited from the integer lattice. Fixing the selected corners reduces the remaining port choices to Boolean implications. If the forced closures are consistent and, in independent mode, the chosen corners are independent, the minimum extension has size |C| + f + ν(J), where C is the corner set, f counts forced selected ports and ν(J) is a maximum matching in a bipartite reachability graph. Minimizing over corner labels gives both domination numbers, with an exact criterion for their equality. This reduction does not require connectedness or bounded width.

For the finite Menger voxel graphs G_n, defined by ternary digit restrictions and face adjacency, we prove γ(G_n) = i(G_n) = 6 for n = 1 and γ(G_n) = i(G_n) = 4 × 20^(n−1) + 4 for every n ≥ 2. The upper bound is attained by an independent parity construction; the unrestricted lower bound follows from a weighted neighborhood packing and a finite local verification valid at every level.

**Keywords:** domination number; independent domination; perforated grids; Hall deficiency; Menger graphs; formal verification. **MSC2020:** 05C69 (primary); 05C70, 05C85 (secondary).

## Main results

### 1. Exact fixed-corner domination extensions on perforated square grids

[Theorem 1 and proof](Article.en.pdf#page=2) · [Formal proof](FinalHall.lean) · [Statement](ChallengeHall.lean) · [Finite controls](certificates/hall/junction-hall-independent.json).

For every finite coarse mask H of eight-point rings with Manhattan adjacency, and a feasible fixed corner label C, the exact cost of the best extension is |C| + f + ν(J), where f counts forced selected ports and ν(J) is a maximum matching in the bipartite free implication-reachability graph. Independent mode additionally requires independent junction choices and consistent forced closures. Minimizing over all labels yields both global domination numbers. The minimum gap is the minimum, over labels, of the ordinary excess above its optimum plus the independent penalty; equality holds exactly at an ordinary-optimal label with zero independent penalty. The remaining outer label optimization need not be polynomial. See the continuation of Section 2 for the exact all-integer budget equivalence and gap formula.

### 2. Exact domination and independent domination of finite Menger graphs

[Theorem 2 and proof](Article.en.pdf#page=4) · [Formal proof](SolutionMenger.lean) · [Statement](ChallengeMenger.lean) · [Weight certificate](certificates/menger/menger-exact-all-level.json).

For the discrete graph of retained ternary voxels with face adjacency, γ(G_n) = i(G_n) = 6 for n = 1, and γ(G_n) = i(G_n) = 4 × 20^(n−1) + 4 for every integer n ≥ 2. An explicit independent construction attains the unrestricted lower bound from a weighted packing certificate and the all-level local reduction. The formula is not inferred by extrapolation.

## Changes from the previous version

This editorial revision clarifies theorem titles, typography, bibliography and proof navigation; all mathematical statements and retained formal evidence are unchanged.

[Immediate predecessor (v3)](https://doi.org/10.5281/zenodo.25116925). Earlier release: [v1.1](https://doi.org/10.5281/zenodo.25027697).

## Reproducibility

Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The source-lock.json file binds all 37 source modules. Run lake build with the pinned dependency lock. The library includes two intentionally admitted standalone statement oracles; neither is imported by a solution root, and the negative fixtures are excluded. A successful build alone is not proof acceptance. See [formal verification instructions](REPRODUCIBILITY.md) for proof exports, comparison configuration, independent certificate checks and source attribution. The accepted formal and independent comparator checks are distinct from human peer review.

## Rights and AI assistance

Original manuscript CC BY 4.0; original software Apache-2.0, to the extent rights are held. See [licensing](LICENSING.md) and [third-party notices](THIRD-PARTY-NOTICES.md).

This work was carried out with substantial assistance from GPT-6.2.

## Revision history

[Previous version v3](https://doi.org/10.5281/zenodo.25116925). This editorial revision improves attribution, typography, and proof navigation; the mathematical results are unchanged.
