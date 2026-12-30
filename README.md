# A uniform gap for angular vehicle routing

Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization. All 3 of 3 compared theorems are proved with
the standard axioms `propext`, `Classical.choice` and `Quot.sound` and no external hypotheses.

> Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Result page: https://mathdiscoveries.org/results/uniform-counterexample-nie-zhou-angular-partition

## The question

Nie and Zhou ([arXiv:2304.11281v1](https://arxiv.org/abs/2304.11281v1), Conjecture 2, repeated as Conjecture 8 of the ESA 2024 version) study `n`
independent uniform customers in the unit square, a depot `O` and vehicles of capacity `k`. Their
Algorithm 1 sorts the customers by angle around `O`, cuts this order into blocks of `M k`
customers and serves every block separately. The conjecture says that for every `ε > 0` some
constant `M` makes the total length at most `(1 + ε) OPT` with probability tending to one, for
every choice of capacities.

## Compared theorems

| Theorem | Statement |
|---|---|
| `uniform_gap_near_unitSquare` | There are absolute constants gamma > 0 and rho > 0, a finite set Lambda of positive reals and an absolute k_0 such that every depot O within distance rho of the unit square violates Conjecture 2 and has scales L_k in Lambda (k >= k_0), chosen before the sample and the block parameters, with the following property: for floor(L_k^2 k^2) independent uniform customers and every sequence M_k >= 1 with M_k/k -> 0, the exact block optimum satisfies S_{M_k} >= (1+gamma) OPT with probability tending to one. |
| `uniform_gap_feasible_outputs` | The same loss bound with S_{M_k} replaced by the length of any feasible blockwise output: with probability tending to one, every choice of a feasible plan for each block has total length at least (1+gamma) OPT. |
| `nieZhouConjecture_fails_near_unitSquare` | For some rho > 0, Conjecture 2 of Nie and Zhou is false for every depot at distance at most rho from the closed unit square, including depots at positive distance outside it. |

The statements are in [Challenge.lean](Challenge.lean), whose three `sorry` are comparator
placeholders. [Solution.lean](Solution.lean) imports the proofs.

## Modules

- `Defs`: route length, plans, `OPT`, sweep order, blocks, the sample law and the conjecture.
- `Cost`, `Prob`: deterministic cost estimates and probability tools.
- `BHH`: the limit of the expected tour length at density `k²`, divided by `k`, and upper and lower
  bounds for the expected cost.
- `Mix`, `Variation`, `Deform`, `Symm`, `EdgeEst`, `TestFn`, `Core`: a finite list of fans
  such that, for every large `k`, serving the cones of one of them separately costs in expectation at
  least `η k` more than the optimum, with a fixed `η > 0`.
- `Sweep`, `Main`: transfer of this loss to the sweep heuristic for large `k`, uniformly in the depot.
- `TransferLemma`: scales and partitions of the circle into arcs are selected from a finite list. If, at a
  depot in the unit square, serving the sectors over the arcs separately costs at least `d k` more than the
  optimum with probability tending to one, for a fixed `d > 0`, then the sweep heuristic costs at least
  `d k / 2` more than the optimum with probability tending to one, at each nearby depot and for all
  `M_k ≥ 1` with `M_k/k → 0`. It is not one of the compared
  theorems, and they do not use it.
- `RadialKernel`: two lemmas on signed radial kernels that satisfy a variation identity and further
  conditions stated there, a density formula and the resulting radial profile. The compared theorems
  do not use them.
- `Results`: the compared theorems.
- `Sanity`: tests of the definitions and satisfiability of the hypotheses.
- `Verify`: axiom reports.

## Limits

- The constants `γ`, `ρ`, `Λ` and `k₀` are shown to exist; no numerical value is given.
- The counterexample uses `k` of order `√n`. Nothing is claimed for other growth rates.
- Depots farther than `ρ` from the square are not covered.
- The proof formalized here is written out in [sources/lean-proof.md](sources/lean-proof.md). It uses finite
  sums and fixed numbers of uniform points. The research deposit also contains a written proof by another
  route, through Poisson samples and limiting sector densities. That proof is not part of this package and
  its stochastic steps are not formalized.

## Prior Work and Antecedents

- J. Beardwood, J. H. Halton and J. M. Hammersley, “The shortest path through many points” (1959), [doi:10.1017/S0305004100034095](https://doi.org/10.1017/S0305004100034095). The package derives the mean tour bound directly.

- Mathieu, Zhou, "Probabilistic Analysis of Euclidean Capacitated Vehicle Routing" ([arXiv:2109.06958](https://arxiv.org/abs/2109.06958), [ISAAC 2021](https://doi.org/10.4230/LIPIcs.ISAAC.2021.43)). We adapt the mixed tours in Section 3.1 and derive the mean tour limit independently. Lemma 5 there states the almost sure limit.
- Nie, Zhou, "Euclidean Capacitated Vehicle Routing in the Random Setting: A 1.55-Approximation Algorithm" ([arXiv:2304.11281](https://arxiv.org/abs/2304.11281); ESA 2024, [doi:10.4230/lipics.esa.2024.91](https://doi.org/10.4230/lipics.esa.2024.91)).
- Y. Chen (2023), [A survey of approximation algorithms for capacitated vehicle routing problems](https://arxiv.org/abs/2306.01826v1). The preprint describes the sweep upper bound.
- J. Zhao et al. (2026), [Approximation Algorithms for Vehicle Routing Problems: A Survey](https://doi.org/10.1109/COMST.2026.3731146). The full text is closed and was not read. The abstract, the indexed sentence on Nie and Zhou and the list of references were checked.
- S. Miltenburg (2026), [On the Complexity of the Euclidean Capacitated Vehicle Routing Problem](https://mapsp2026.webspace.durham.ac.uk/wp-content/uploads/sites/415/2026/06/proceedings.pdf#page=92). MAPSP (2026), Proceedings of the 17th Workshop on Models and Algorithms for Planning and Scheduling Problems, pp. 92–94. The reduction uses capacity three in three dimensions.
- Z. Friggstad, F. Grandoni and R. Mousavi (2026), [Breaching the 2-Approximation Barrier for Euclidean Capacitated Vehicle Routing](https://doi.org/10.1137/1.9781611978971.97). The algorithm can choose its groups freely.
- Z. Friggstad, F. Grandoni, R. Mousavi, K. Ren and M. R. Salavatipour (2026), [A PTAS for Euclidean Capacitated Vehicle Routing](https://arxiv.org/abs/2611.19018v1). Theorem 1 gives a factor 1+ε for every planar unit-demand instance by a different algorithm. The full text was read.
- A. Das and C. Mathieu (2008), [A quasi-polynomial time approximation scheme for Euclidean capacitated vehicle routing](https://arxiv.org/abs/0812.1595v1). The earlier quasi-polynomial scheme. The full text was read.
- W. Fan (2026), [Asymptotic Scaling of Planar Covering Routes](https://arxiv.org/abs/2612.20384v1). A square-root law for one covering route, without vehicle capacity or depot in its theorems. The full text was read.
- J. Gaudio and C. K. Guan (2026), [An Improved Upper Bound for the Euclidean TSP Constant Using Band Crossovers](https://arxiv.org/abs/2602.11250v1). An upper bound on the constant of the shortest tour law. The full text was read.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
