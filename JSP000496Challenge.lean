module

public import Mathlib

/-!
# JSP-000496 / Erdős Problem #611 — Statement of Record (`Challenge`)

This module states the verbatim definitions and theorems for **Erdős Problem #611**
(from `FormalConjectures/ErdosProblems/611.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`):

1. **Part (i) disproof (`Erdos611.erdos_611_parts_i_disproved` and strict variant)**:
   Refutes the conjecture of Erdős, Gallai, and Tuza (1992) that every graph on $n$ vertices
   whose maximal cliques all have size at least $cn$ satisfies $\tau(G) = o_c(n)$.
2. **Part (ii) exact asymptotics (`Erdos611.erdos_611_parts_ii_complete` / `Erdos611.erdos_611.parts.ii`)**:
   Proves that for every $0 < c < 1$, the minimal maximal-clique lower bound $k_c(n)$ forcing
   $\tau(G) < (1 - c)n$ satisfies $k_c(n) = \Theta(n)$.
3. **Complete unified resolution (`Erdos611.erdos_611_complete_resolution` and strict variant)**:
   Conjunction of the unconditional Part (i) disproof and Part (ii) $\Theta(n)$ theorem.
4. **Bollobás–Erdős threshold variants (`Erdos611.erdos_611.variants.bollobas_erdos` and `bollobas_erdos_sharp`)**:
   If every maximal clique has size at least $n + 3 - 2\sqrt{n}$ then $\tau(G) = 1$, and this
   threshold is sharp at $n = m^2$ ($m \ge 2$).
-/

@[expose] public section

open Filter SimpleGraph

namespace SimpleGraph

/-- The set of sizes of inclusion-maximal cliques of `G`. -/
def cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  {k | ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S ∧ S.card = k}

/-- `s` is an inclusion-maximal clique of `G` with at least 2 vertices. -/
def IsBigMaximalClique {V : Type} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every inclusion-maximal clique of `G` with at least 2 vertices. -/
def IsCliqueTransversal {V : Type} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number `τ(G)`: the minimum cardinality of a clique transversal. -/
noncomputable def cliqueTransversalNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace Erdos611

/-- `AllMaximalCliquesAtLeast G k` means that every maximal clique of `G` has at least `k`
vertices. -/
def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

/-- `cliqueThreshold c n` is `k_c(n)`: the least `k` such that every graph on `n` vertices whose
maximal cliques all have at least `k` vertices satisfies `τ(G) < (1 - c)n`. -/
noncomputable def cliqueThreshold (c : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ G : SimpleGraph (Fin n), AllMaximalCliquesAtLeast G (k : ℝ) →
    (G.cliqueTransversalNumber : ℝ) < (1 - c) * (n : ℝ)}

/-- Exact asymptotic target function for `erdos_611.parts.ii`: `k_c(n) = Θ(n)`. -/
def erdos_611.parts.ii.answer (_c : ℝ) : ℕ → ℝ := fun n => (n : ℝ)

/-- Bollobás–Erdős (1992): if every maximal clique of a graph on `n` vertices has at least
`n + 3 - 2√n` vertices, then `τ(G) = 1`. -/
theorem erdos_611.variants.bollobas_erdos :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G ((n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ)) →
        G.cliqueTransversalNumber = 1 := by
  sorry

/-- Sharpness of the Bollobás–Erdős threshold at `n = m^2` (`m ≥ 2`). -/
theorem erdos_611.variants.bollobas_erdos_sharp :
    ∀ m : ℕ, 2 ≤ m → ∃ G : SimpleGraph (Fin (m ^ 2)),
      AllMaximalCliquesAtLeast G ((m : ℝ) ^ 2 + 2 - 2 * (m : ℝ)) ∧
        2 ≤ G.cliqueTransversalNumber := by
  sorry

/-- Unconditional disproof of Erdős Problem #611 Part (i). -/
theorem erdos_611_parts_i_disproved :
    ¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)) := by
  sorry

/-- Unconditional disproof of Erdős Problem #611 Part (i) (strict `<` inequality variant). -/
theorem erdos_611_parts_i_strict_disproved :
    ¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) < ε * (n : ℝ)) := by
  sorry

/-- Unconditional resolution of Erdős Problem #611 Part (ii): `k_c(n) = Θ(n)` for `0 < c < 1`. -/
theorem erdos_611_parts_ii_complete :
    ∀ c : ℝ, 0 < c → c < 1 →
      (fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ)) := by
  sorry

/-- Exact `FormalConjectures/ErdosProblems/611.lean` Part (ii) theorem alias. -/
theorem erdos_611.parts.ii :
    ∀ c : ℝ, 0 < c → c < 1 →
      (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] erdos_611.parts.ii.answer c := by
  sorry

/-- Complete unconditional resolution of Erdős Problem #611 (`¬ parts.i ∧ parts.ii`). -/
theorem erdos_611_complete_resolution :
    (¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ))) ∧
    (∀ c : ℝ, 0 < c → c < 1 →
      (fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ))) := by
  sorry

/-- Complete unconditional resolution of Erdős Problem #611 (strict `<` Part (i) variant ∧ Part (ii)). -/
theorem erdos_611_complete_resolution_strict :
    (¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) < ε * (n : ℝ))) ∧
    (∀ c : ℝ, 0 < c → c < 1 →
      (fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ))) := by
  sorry

end Erdos611

end
