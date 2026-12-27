# Search log

> This package omits the external script described here.

Claim: A uniform counterexample to Nie and Zhou’s angular partition conjecture near the unit square
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-22T04:20:34Z | arxiv |  |  | all:"capacitated vehicle routing" AND all:"random" AND (all:"Nie" OR all:"angular" OR all:"sweep") | 1 | 1 | records/20261222T042034Z-arxiv-all-capacitated-vehicle-routing-and-all.json |
| 2026-12-22T04:20:45Z | hexagon |  |  | capacitated vehicle routing random Euclidean angular partition Nie Zhou | 0 | 0 | records/20261222T042045Z-hexagon-capacitated-vehicle-routing-random-eucli.json |
| 2026-12-22T04:21:06Z | datacite |  |  | Nie AND (CVRP OR "vehicle routing" OR "angular partition") | 3 | 3 | records/20261222T042106Z-datacite-nie-and-cvrp-or-vehicle-routing-or-angul.json |
| 2026-12-22T04:21:42Z | oeis |  |  | capacitated vehicle routing | 0 | 0 | records/20261222T042142Z-oeis-capacitated-vehicle-routing.json |
| 2026-12-22T04:22:04Z | scholar |  | novelty | "Euclidean Capacitated Vehicle Routing" "Nie" "Zhou" OR "angular partition" CVRP |  | 1 | records/20261222T042202Z-scholar-euclidean-capacitated-vehicle-routing-ni.json |
| 2026-12-22T04:22:29Z | core |  | novelty | abstract:(capacitated AND vehicle AND routing) random Euclidean sweep | 2 | 2 | records/20261222T042227Z-core-capacitated-vehicle-routing-random-eucli.json |
| 2026-12-22T04:23:14Z | arxiv |  |  | all:"capacitated vehicle routing" AND all:"random" | 14 | 10 | records/20261222T042314Z-arxiv-all-capacitated-vehicle-routing-and-all.json |
| 2026-12-22T04:23:28Z | datacite |  |  | Zhou AND ("vehicle routing" OR CVRP) AND (random OR angular OR sweep) | 5 | 5 | records/20261222T042328Z-datacite-zhou-and-vehicle-routing-or-cvrp-and-ran.json |
| 2026-12-22T04:23:47Z | scholar |  | novelty | "Euclidean Capacitated Vehicle Routing in" "Random Setting" "1.55" |  | 1 | records/20261222T042346Z-scholar-euclidean-capacitated-vehicle-routing-in.json |
| 2026-12-22T04:24:14Z | zbmath |  |  | capacitated vehicle routing random Euclidean |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:2304.11281v1 | Euclidean Capacitated Vehicle Routing in Random Setting: A 1.55-Approximation Algorithm | relative | Originating paper by Nie and Zhou posing Conjecture 2 (that Algorithm 1 with constant parameter M achieves a (1+eps)-approximation a.a.s. for random unit-demand Euclidean CVRP); proves a 1.55-approximation upper bound but leaves Conjecture 2 open. |
| C2 | datacite | doi:10.4230/lipics.esa.2024.91 | Euclidean Capacitated Vehicle Routing in the Random Setting: A 1.55-Approximation Algorithm | relative | Published ESA 2024 proceedings version of Nie and Zhou (arXiv:2304.11281); proves the 1.55-approximation upper bound via sweep heuristic plus Arora framework and leaves the PTAS/angular-partition conjecture open. |
| C3 | arxiv | arXiv:2109.06958v1 | Probabilistic Analysis of Euclidean Capacitated Vehicle Routing | relative | Prior probabilistic analysis by Mathieu and Zhou (ISAAC 2021) proving a 1.915-approximation a.a.s. for Iterated Tour Partitioning in random Euclidean CVRP; does not address Nie and Zhou Conjecture 2 or sublinear-M angular partition lower bounds. |

## Unavailable

## Not searched

- OpenAlex API was in rate-limit cooldown until 2026-12-22T19:53:00Z (HTTP 429) and was not queried directly; covered instead via DataCite, arXiv, Google Scholar, and CORE.
- zbMATH Open API returned HTTP 502 Proxy Error during this session and could not be queried.
- Paywalled print monographs, non-digitized conference proceedings, unpublished seminar notes, and private GitHub repositories were not searched.
