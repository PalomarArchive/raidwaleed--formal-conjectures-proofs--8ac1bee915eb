# Formal Conjectures Proofs (Lean 4)

Standalone, sorry-free Lean 4 (`v4.33.1`, Mathlib only) proofs for theorems from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

Shared definitions under `FormalConjecturesProofs/Shared/` are adapted from `FormalConjecturesForMathlib` under the Apache-2.0 license.

## Proved Theorems

| PR | Category | Declaration | File |
|---|---|---|---|
| [#10136](https://github.com/google-deepmind/formal-conjectures/pull/10136) | `textbook` | `log_lower_bound` | [`FormalConjecturesProofs/Wikipedia/LogRankConjecture.lean#L129`](FormalConjecturesProofs/Wikipedia/LogRankConjecture.lean#L129) |
| [#10139](https://github.com/google-deepmind/formal-conjectures/pull/10139) | `textbook` | `isGenericRank_matrix` | [`FormalConjecturesProofs/Arxiv/TensorRank.lean#L175`](FormalConjecturesProofs/Arxiv/TensorRank.lean#L175) |
| [#10140](https://github.com/google-deepmind/formal-conjectures/pull/10140) | `textbook` | `exists_not_hasResolution_of_not_perfectField` | [`FormalConjecturesProofs/Wikipedia/ResolutionOfSingularities.lean#L108`](FormalConjecturesProofs/Wikipedia/ResolutionOfSingularities.lean#L108) |
| [#10135](https://github.com/google-deepmind/formal-conjectures/pull/10135) | `research solved` | `green_22.variants.lower_nine` | [`FormalConjecturesProofs/GreensOpenProblems/Green22LowerNine.lean#L77`](FormalConjecturesProofs/GreensOpenProblems/Green22LowerNine.lean#L77) |
| [#10141](https://github.com/google-deepmind/formal-conjectures/pull/10141) | `research solved` | `erdos_1127.variants.erdos_hajnal` | [`FormalConjecturesProofs/ErdosProblems/Erdos1127Hajnal.lean#L61`](FormalConjecturesProofs/ErdosProblems/Erdos1127Hajnal.lean#L61) |
| [#10137](https://github.com/google-deepmind/formal-conjectures/pull/10137) | `research solved` | `erdos_590.variants.ge_three_false` | [`FormalConjecturesProofs/ErdosProblems/Erdos590GeThreeFalse.lean#L43`](FormalConjecturesProofs/ErdosProblems/Erdos590GeThreeFalse.lean#L43) |
| [#10138](https://github.com/google-deepmind/formal-conjectures/pull/10138) | `research solved` | `erdos_877.variants.cameron_erdos` | [`FormalConjecturesProofs/ErdosProblems/Erdos877CameronErdos.lean#L56`](FormalConjecturesProofs/ErdosProblems/Erdos877CameronErdos.lean#L56) |
| [#10142](https://github.com/google-deepmind/formal-conjectures/pull/10142) | `research solved` | `erdos_1127.variants.erdos_kakutani` | [`FormalConjecturesProofs/ErdosProblems/Erdos1127Kakutani.lean#L59`](FormalConjecturesProofs/ErdosProblems/Erdos1127Kakutani.lean#L59) |
| [#10143](https://github.com/google-deepmind/formal-conjectures/pull/10143) | `research solved` | `conjecture255.variants.fixed_total_domination_sharp` | [`FormalConjecturesProofs/WrittenOnTheWallII/GraphConjecture255Sharp.lean#L84`](FormalConjecturesProofs/WrittenOnTheWallII/GraphConjecture255Sharp.lean#L84) |
| [#10144](https://github.com/google-deepmind/formal-conjectures/pull/10144) | `research solved` | `erdos_762.variants.steiner` | [`FormalConjecturesProofs/ErdosProblems/Erdos762Steiner.lean#L40`](FormalConjecturesProofs/ErdosProblems/Erdos762Steiner.lean#L40) |
| [#10145](https://github.com/google-deepmind/formal-conjectures/pull/10145) | `research solved` | `conjecture401a` | [`FormalConjecturesProofs/WrittenOnTheWallII/GraphConjecture401a.lean#L72`](FormalConjecturesProofs/WrittenOnTheWallII/GraphConjecture401a.lean#L72) |
| [#10146](https://github.com/google-deepmind/formal-conjectures/pull/10146) | `research solved` | `erdos_214.variants.egmrss` | [`FormalConjecturesProofs/ErdosProblems/Erdos214Egmrss.lean#L315`](FormalConjecturesProofs/ErdosProblems/Erdos214Egmrss.lean#L315) |
| [#10147](https://github.com/google-deepmind/formal-conjectures/pull/10147) | `research solved` | `erdos_1100.variants.erdos_tenenbaum_g` | [`FormalConjecturesProofs/ErdosProblems/Erdos1100Tenenbaum.lean#L119`](FormalConjecturesProofs/ErdosProblems/Erdos1100Tenenbaum.lean#L119) |
| [#10148](https://github.com/google-deepmind/formal-conjectures/pull/10148) | `research solved` | `erdos_860.variants.erdos_selfridge_lower` | [`FormalConjecturesProofs/ErdosProblems/Erdos860SelfridgeLower.lean#L65`](FormalConjecturesProofs/ErdosProblems/Erdos860SelfridgeLower.lean#L65) |
| [#10149](https://github.com/google-deepmind/formal-conjectures/pull/10149) | `research solved` | `erdos_214.variants.juhasz_twelve_points` | [`FormalConjecturesProofs/ErdosProblems/Erdos214JuhaszTwelve.lean#L172`](FormalConjecturesProofs/ErdosProblems/Erdos214JuhaszTwelve.lean#L172) |
| [#10150](https://github.com/google-deepmind/formal-conjectures/pull/10150) | `research solved` | `exists_connected_component_contains_two_roots` | [`FormalConjecturesProofs/ErdosProblems/Erdos1041TwoRoots.lean#L55`](FormalConjecturesProofs/ErdosProblems/Erdos1041TwoRoots.lean#L55) |

## Build

```bash
lake exe cache get
lake build
```

