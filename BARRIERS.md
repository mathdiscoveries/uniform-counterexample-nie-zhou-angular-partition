# Formalization barriers (`AngularPartitionConjectureCounterexample`)

**Status:** 0 barriers. All 3 of 3 target claims are proved in Lean 4 with the standard
axioms and no external hypotheses. The three supporting lemmas (transfer lemma, kernel lemma, profile
lemma) are proved as well.

## Scope notes

- The mixed routes adapt the idea in Mathieu and Zhou, arXiv:2109.06958v1, Section 3.1.
  The construction and the tour estimates are proved within the library.

- Block costs in the first compared theorem are exact block minima. The algorithm may use
  approximate block solutions; the second compared theorem covers every feasible output.
- The kernel and profile lemmas hold for an arbitrary signed radial kernel with the stated properties. The
  target claims do not use them.
- The research deposit also contains a written proof by another route, through Poisson samples and
  limiting sector densities. It is not part of this package and its stochastic steps are not formalized.
- The constants are obtained by compactness and limiting arguments and are not computed.
