# Formalized Proofs of 13 Results from Formal Conjectures (Lean 4)

This standalone Lean 4 (`v4.36.0` / Mathlib) repository provides complete, sorry-free machine-checked proofs of 13 known results formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) across Erdős Problems (#214, #590, #762, #860, #877, #1041, #1100, #1127), Ben Green's Open Problems (#22), and Ermelinda DeLaViña's *Written on the Wall II* (#255 sharpness, #401a counterexample).

All 13 statements selected in `comparator.json` are already known results in the mathematical literature (tagged `research solved` in `google-deepmind/formal-conjectures`); this repository provides standalone Lean 4 formalizations of their proofs.

## Plain-Language Account of the 13 Selected Theorems

1. **Green's Open Problem 22 — Lower bound 9** (`Green22.green_22.variants.lower_nine`, PR #10135)
   - **Statement:** For every positive integer `r ≥ 1` and every `N : ℕ`, if every `r`-coloring of `{1, …, N}` contains integers `x, y ≥ 3` such that `x + y` and `x · y` both lie in `{1, …, N}` and have the same color, then `9 ≤ N` (since `{1, …, 8}` contains no pair `x, y ≥ 3` with `x · y ≤ 8`).

2. **Erdős Problem 1127 — Erdős–Hajnal theorem** (`Erdos1127.erdos_1127.variants.erdos_hajnal`, PR #10141)
   - **Statement:** Assuming the continuum hypothesis fails (`ℵ₁ < 𝔠`), the real line `ℝ` cannot be partitioned into countably many subsets `A : ℕ → Set ℝ` such that every `A i` has pairwise distinct distances.

3. **Erdős Problem 1127 — Erdős–Kakutani theorem** (`Erdos1127.erdos_1127.variants.erdos_kakutani`, PR #10142)
   - **Statement:** The continuum hypothesis (`𝔠 = ℵ₁`) holds if and only if `ℝ \ {0}` can be written as a countable union of subsets `A i`, each linearly independent over `ℚ`.

4. **Erdős Problem 590 — Failure of the partition relation for `n ≥ 3`** (`Erdos590.erdos_590.variants.ge_three_false`, PR #10137)
   - **Statement:** For every natural number `n ≥ 3`, the ordinal-cardinal partition relation `ω^n → (ω^n, 3)²` (`OrdinalCardinalRamsey (ω ^ n) (ω ^ n) 3`) fails (Specker / Erdős–Rado / Galvin–Larson).

5. **Erdős Problem 877 — Cameron–Erdős lower bound on maximal sum-free sets** (`Erdos877.erdos_877.variants.cameron_erdos`, PR #10138)
   - **Statement:** Let `fm n` be the number of maximal sum-free subsets of `{1, …, n}`. Then for all sufficiently large `n`, `2^(n / 4) < fm n`.

6. **Written on the Wall II, Conjecture 255 — Sharpness for fixed total domination number** (`WrittenOnTheWallII.GraphConjecture255.conjecture255.variants.fixed_total_domination_sharp`, PR #10143)
   - **Statement:** For every integer `t ≥ 2` and every real `c > t / (t − 1)`, there exists a finite connected simple graph `G` with total domination number `γ_t(G) = t` such that `t · maxEdgeNeighborhood(G) < c · |center(G)|`, where `maxEdgeNeighborhood(G)` is the maximum cardinality of `N(u) ∪ N(v)` over all edges `uv` of `G`.

7. **Erdős Problem 762 — Steiner's counterexample (`ω = 4, z = 4, χ = 7`)** (`Erdos762.erdos_762.variants.steiner`, PR #10144)
   - **Statement:** There exists a finite simple graph `G` on `Fin n` with clique number `4`, cochromatic number `4`, and chromatic number `7` (showing `χ(G)` can exceed `z(G) + 2` even when `ω(G) = 4`).

8. **Written on the Wall II, Conjecture 401a — Counterexample** (`WrittenOnTheWallII.GraphConjecture401a.conjecture401a`, PR #10145)
   - **Statement:** It is false that every finite connected simple graph `G` on more than two vertices satisfies `γ_2(G) ≤ 1 + ⌊Tmax / avgDisp⌋`, where `γ_2(G)` is the 2-domination number, `Tmax = max_v ∑_w dist(v, w)`, and `avgDisp` is the average over all vertices `v` of the number of distinct degrees among neighbors of `v`.

9. **Erdős Problem 214 — EGMRSS bounds (`3 ≤ k ≤ 10¹²`)** (`Erdos214.erdos_214.variants.egmrss`, PR #10146)
   - **Statement:** Let `k` be the supremum of integers `n` such that for every unit-distance-avoiding set `S ⊆ ℝ²`, every injective `n`-point configuration in `ℝ²` has a congruent copy inside `Sᶜ`. Then `3 ≤ k ≤ 10¹²` (Erdős–Graham–Montgomery–Rothschild–Spencer–Straus 1975).

10. **Erdős Problem 214 — Juhász's 12-point theorem** (`Erdos214.erdos_214.variants.juhasz_twelve_points`, PR #10149)
    - **Statement:** `¬ HasRedCopies 12`: there exist a unit-distance-avoiding set `S ⊆ ℝ²` and a 12-point configuration in `ℝ²` with no congruent copy in `Sᶜ` (Juhász 1979).

11. **Erdős Problem 1100 — Erdős–Tenenbaum upper bound on `g(k)`** (`Erdos1100.erdos_1100.variants.erdos_tenenbaum_g`, PR #10147)
    - **Statement:** For a positive integer `n`, let `tauPerp(n)` count consecutive pairs of divisors of `n` (in increasing order) that are coprime, and let `g(k)` be the supremum of `tauPerp(n)` over squarefree `n` with `k` distinct prime factors. Then `g(k) ≤ 3 · (3 / 2^(2/3))^k` for all `k : ℕ`.

12. **Erdős Problem 860 — Erdős–Selfridge lower bound** (`Erdos860.erdos_860.variants.erdos_selfridge_lower`, PR #10148)
    - **Statement:** Let `h(n)` be the least `L` such that every interval `(m, m + L)` (`m ≥ 1`) contains distinct integers divisible by the first `π(n)` primes respectively. For every `ε > 0`, `(3 − ε) · n ≤ h(n)` holds for infinitely many `n`.

13. **Erdős Problem 1041 — Connected component with two roots** (`Erdos1041.exists_connected_component_contains_two_roots`, PR #10150)
    - **Statement:** For every monic complex polynomial `f ∈ ℂ[X]` of degree `n ≥ 2` whose roots all lie in the open unit disk `Metric.ball 0 1`, the sublevel set `{z ∈ ℂ | ‖f(z)‖ < 1}` has a connected component `C` containing at least two roots of `f` (counted with multiplicity).

## Relationship to Upstream Sources

- The Lean theorem statements and shared definitions under `FormalConjecturesProofs/Shared/` are adapted under Apache-2.0 from `google-deepmind/formal-conjectures` (`PRs #10135, #10137, #10138, #10141–#10150`).
- To satisfy Palomar's standalone challenge compilation contract, `Challenge.lean` imports only `Mathlib` and inlines the required shared definitions verbatim, while `Solution.lean` imports the corresponding proof modules.

## Review Status

All 13 declarations are machine-checked by Lean 4 (`v4.36.0`) and `lake comparator` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and were self-checked by the author (`Raidh Shaaz Waleed`). The corresponding pull requests (`#10135, #10137, #10138, #10141–#10150`) were submitted to `google-deepmind/formal-conjectures`, where maintainers requested moving long proofs out of the problem files into a Palomar-registered external repository.

## Build & Verify

```bash
lake exe cache get
lake build
lake comparator
```
