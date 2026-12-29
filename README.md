# JSP-000496 / Erdős Problem #611 — Unconditional Lean 4 Formalization

Self-contained, zero-`sorry`, zero-custom-axiom Lean 4 (`v4.36.0`) formalization completely resolving **Erdős Problem #611** ([JSP-000496](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0401-0500.md#JSP-000496), [erdosproblems.com/611](https://www.erdosproblems.com/611), Erdős–Gallai–Tuza 1992 *Discrete Math.* 108, Problem 2, p. 280):

1. **Part I Disproof (`Erdos611.erdos_611_parts_i_disproved`)**: Unconditionally refutes `erdos_611.parts.i` (and its strict-inequality corollary `Erdos611.erdos_611_parts_i_strict_disproved`), proving that there exist $c, \varepsilon > 0$ and arbitrarily large $n$-vertex graphs whose maximal cliques all have size at least $c n$ while $\tau(G) > \varepsilon n$.
2. **Part II Exact Asymptotics (`Erdos611.erdos_611.parts.ii` / `Erdos611.erdos_611_parts_ii_complete`)**: Unconditionally proves that for every $0 < c < 1$, the clique threshold $k_c(n)$ satisfies
   $$k_c(n) = \Theta(n), \quad \text{i.e., } \texttt{(fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ))}.$$
3. **Unified Complete Resolution (`Erdos611.erdos_611_complete_resolution`)**: Direct conjunction of the unconditional Part I disproof and Part II $\Theta(n)$ resolution.
4. **Bollobás–Erdős Variants (`Erdos611.erdos_611.variants.bollobas_erdos` & `Erdos611.erdos_611.variants.bollobas_erdos_sharp`)**: Formalized unconditionally for 100% coverage of all four declarations in `FormalConjectures/ErdosProblems/611.lean`.

## Repository Structure

| File | Description |
| --- | --- |
| `lean-toolchain` | Pinned Lean version: `leanprover/lean4:v4.36.0` |
| `lakefile.toml` | Lake package manifest pinned to Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `lake-manifest.json` | Exact transitive dependency lockfile |
| `JSP000496.lean` | Root library entrypoint importing `JSP000496.Main` |
| `JSP000496/Main.lean` | Self-contained 10,952-line formalization (`SimpleGraph` canonical definitions, Stage 0 → Stage 1 → Stage 2 + Twin Padding `BipartiteThm1`, Part II line-placed $D$-clique blowup, Bollobás–Erdős variants, and top-level `Erdos611` theorems) |
| `Check.lean` | Standalone verification entrypoint running `#print axioms` on all 8 exported theorems |

## Statement Correspondence (`google-deepmind/formal-conjectures`)

Every core definition and theorem statement in `JSP000496/Main.lean` matches [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/611.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`) verbatim:

| Formal-Conjectures Identifier | Location in `JSP000496/Main.lean` | Resolution Status |
| --- | --- | --- |
| `SimpleGraph.cliqueSizes` | `JSP000496/Main.lean#L40` | Verbatim definition |
| `SimpleGraph.IsBigMaximalClique` | `JSP000496/Main.lean#L44` | Verbatim definition |
| `SimpleGraph.IsCliqueTransversal` | `JSP000496/Main.lean#L48` | Verbatim definition |
| `SimpleGraph.cliqueTransversalNumber` | `JSP000496/Main.lean#L52` | Verbatim definition |
| `Erdos611.AllMaximalCliquesAtLeast` | `JSP000496/Main.lean#L10356` | Verbatim definition |
| `Erdos611.cliqueThreshold` | `JSP000496/Main.lean#L10361` | Verbatim definition |
| `¬ erdos_611.parts.i` | `Erdos611.erdos_611_parts_i_disproved` (`JSP000496/Main.lean#L10902`) | **Disproved unconditionally** (plus strict `<` variant at `#L10910`) |
| `erdos_611.parts.ii` | `Erdos611.erdos_611.parts.ii` (`JSP000496/Main.lean#L10928`) | **Proved unconditionally** with `answer _c n := (n : ℝ)` (`#L10892`) |
| `¬ parts.i ∧ parts.ii` | `Erdos611.erdos_611_complete_resolution` (`JSP000496/Main.lean#L10935`) | **Complete resolution** (plus strict variant at `#L10944`) |
| `erdos_611.variants.bollobas_erdos` | `Erdos611.erdos_611.variants.bollobas_erdos` (`JSP000496/Main.lean#L10450`) | **Proved unconditionally** |
| `erdos_611.variants.bollobas_erdos_sharp` | `Erdos611.erdos_611.variants.bollobas_erdos_sharp` (`JSP000496/Main.lean#L10774`) | **Proved unconditionally** |

## Proof Architecture

1. **Stage 0 → Stage 1 → Stage 2 + Twin Padding (`Erdos611Stage12Bridge`, `#L57–#L7631`)**:
   - Formalizes Adam Henriksson's three-stage probabilistic/combinatorial bipartite graph construction proving `BipartiteThm1`: there exist constants $c, b > 0$ and arbitrarily large $n$-vertex graphs whose maximal cliques all have size at least $c n$ and whose clique transversal number satisfies $\tau(G) \ge b n$ (via complement duality between maximal cliques of $G$ and maximal independent sets of $G^c$).
   - Immediately derives `erdos_611_parts_i_disproved` (refuting `erdos_611.parts.i`).
2. **Part II Amplification (`Erdos611Part2`, `#L7633–#L10350`)**:
   - Formalizes the line-placed $D$-clique blowup construction lifting `BipartiteThm1` to every density $0 < c < 1$, proving $k_c(n) = \Omega_c(n)$ while trivially $k_c(n) \le n + 1 = O(n)$, hence $k_c(n) = \Theta(n)$ (`erdos_611_parts_ii_complete` / `erdos_611.parts.ii`).
3. **Bollobás–Erdős Variants (`Erdos611`, `#L10352–#L10890`)**:
   - Proves the Bollobás–Erdős threshold $\tau(G) = 1$ when all maximal cliques have size $\ge n + 3 - 2\sqrt{n}$ via minimal empty-intersection family double-counting, and sharpness for $n = m^2$ ($m \ge 2$) via the complement of the corona-type grid graph on $\mathrm{Fin}\, m \times \mathrm{Fin}\, m$.

## Reproduction & Verification

Requires [Elan](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.36.0`).

```sh
git clone https://github.com/meishijin10086/jsp-000496-lean.git
cd jsp-000496-lean
lake exe cache get
lake build
lake env lean Check.lean
# On macOS (default 8 MB stack), raise stack limit before running leanchecker:
# ulimit -s 65520
lake env leanchecker JSP000496
lake env leanchecker JSP000496.Main
```

Expected output of `lake env lean Check.lean`:

```text
'Erdos611.erdos_611_parts_i_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos611.erdos_611_parts_i_strict_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos611.erdos_611_parts_ii_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos611.erdos_611.parts.ii' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos611.erdos_611_complete_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos611.erdos_611_complete_resolution_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos611.erdos_611.variants.bollobas_erdos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos611.erdos_611.variants.bollobas_erdos_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The source files contain **zero** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, or `partial` declarations.

## Attribution

- **Original problem**: Paul Erdős, Tibor Gallai, and Zsolt Tuza, *Covering the cliques of a graph with vertices*, Discrete Mathematics 108 (1992), 279–289, Problem 2, p. 280 ([erdosproblems.com/611](https://www.erdosproblems.com/611)).
- **Mathematical solution**: Adam Henriksson, *Linear transversals for large maximal cliques* (v1, Theorems 1 and 2, p. 1, Zenodo record [24988604](https://doi.org/10.5281/zenodo.24988604), 8 December 2026; submitted in [TheJustinSunPrize/awards#5950](https://github.com/TheJustinSunPrize/awards/pull/5950)).
- **Formal statement origin**: `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/611.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`).
- **Lean 4 formalization**: Independently formalized and verified by [`meishijin10086`](https://github.com/meishijin10086) in this personal repository with AI assistance (Google Gemini). No prior Lean formalization of Erdős Problem #611 Parts I & II was consulted or reused.
