module

public import Mathlib

@[expose] public section


/-!
# JSP-000496 / Erdős Problem #611 — Complete Prize-Ready Lean 4.36 Resolution

Self-contained, zero-`sorry`, zero-custom-axiom Lean 4.36 formalization completely resolving
**Erdős Problem #611** (matching `FormalConjectures/ErdosProblems/611.lean` verbatim):

1. **Part I Disproof (`Erdos611.erdos_611_parts_i_disproved`)**:
   Refutes `erdos_611.parts.i` (and its strict-inequality corollary
   `Erdos611.erdos_611_parts_i_strict_disproved`) unconditionally via Adam Henriksson's
   three-stage construction (Stage 0 → Stage 1 → Stage 2 + Twin Padding → `BipartiteThm1`).
2. **Part II Asymptotic Resolution (`Erdos611.erdos_611_parts_ii_complete` / `Erdos611.erdos_611.parts.ii`)**:
   Proves unconditionally that for every `0 < c < 1`,
   `(fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ))`
   by combining the unconditional `BipartiteThm1` with the line-placed `D`-clique blowup
   amplification (`Erdos611Part2.erdos_611_parts_ii_of_bipartite_thm1`).
3. **Complete Resolution (`Erdos611.erdos_611_complete_resolution`)**:
   Conjunction of the unconditional Part I disproof and unconditional Part II resolution.
4. **Bollobás–Erdős Variants (`Erdos611.erdos_611.variants.bollobas_erdos` & `bollobas_erdos_sharp`)**:
   Included for 100% coverage of all four theorems in `FormalConjectures/ErdosProblems/611.lean`.

## Module Architecture
- `SimpleGraph` (canonical `fc 611` definitions: `cliqueSizes`, `IsBigMaximalClique`,
  `IsCliqueTransversal`, `cliqueTransversalNumber`)
- `Erdos611Stage12Bridge`: Unconditional proof of `BipartiteThm1` and Part I disproof
- `Erdos611Part2`: Line-system `D`-clique blowup amplification (`BipartiteThm1 → erdos_611.parts.ii`)
- `Erdos611`: Verbatim `fc 611` definitions, Bollobás–Erdős variants, and unified unconditional
  top-level prize theorems + `#print axioms` audit
-/

open scoped BigOperators
open Filter SimpleGraph

/-! ### Canonical `formal-conjectures` (`fc 611`) `SimpleGraph` Definitions -/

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

namespace Erdos611Stage12Bridge

/-- `AllMaximalCliquesAtLeast G k` means that every maximal clique of `G` has at least `k`
vertices. -/
def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

/-- Exact official `fc 611` statement `erdos_611.parts.i`. -/
def Erdos611PartIStmt : Prop :=
  ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
      (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)

lemma cliqueTransversalNumber_ge_of_avoid {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (havoid : ∀ T : Finset V, T.card < m → ∃ s, G.IsBigMaximalClique s ∧ ∀ v ∈ s, v ∉ T) :
    m ≤ G.cliqueTransversalNumber := by
  have hne : {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}.Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, ?_, Finset.card_univ⟩
    intro s hs
    have hpos : 0 < s.card := by have := hs.2; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, hv, Finset.mem_univ v⟩
  apply le_csInf hne
  rintro k ⟨T, hT, rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs, hdisj⟩ := havoid T hlt
  obtain ⟨v, hvs, hvT⟩ := hT s hs
  exact hdisj v hvs hvT

lemma isClique_compl_iff_isIndepSet {V : Type} (G : SimpleGraph V) (s : Finset V) :
    Gᶜ.IsClique (s : Set V) ↔ G.IsIndepSet (s : Set V) := by
  constructor
  · intro h a ha b hb hab
    exact ((compl_adj G a b).mp (h ha hb hab)).2
  · intro h a ha b hb hab
    exact (compl_adj G a b).mpr ⟨hab, h ha hb hab⟩

lemma maximal_clique_compl_iff {V : Type} (G : SimpleGraph V) (s : Finset V) :
    Maximal (fun t : Finset V => Gᶜ.IsClique (t : Set V)) s ↔
      Maximal (fun t : Finset V => G.IsIndepSet (t : Set V)) s := by
  simp only [Maximal, isClique_compl_iff_isIndepSet]

/-- Refuting `Erdos611PartIStmt` requires only an unbounded sequence of counterexamples `G` on
`Fin n` with `AllMaximalCliquesAtLeast G (a * n)` and `b * n ≤ G.cliqueTransversalNumber`. -/
theorem disproof_erdos_611_parts_i_of_unbounded_family
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hunb : ∀ N₀ : ℕ, ∃ n ≥ N₀, ∃ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (a * (n : ℝ)) ∧
      b * (n : ℝ) ≤ (G.cliqueTransversalNumber : ℝ)) :
    ¬ Erdos611PartIStmt := by
  intro hpart1
  have hspec := hpart1 (a / 2) (by linarith) (b / 2) (by linarith)
  rw [Filter.eventually_atTop] at hspec
  obtain ⟨N₀, hN₀⟩ := hspec
  obtain ⟨n, hn, G, hmin, htau⟩ := hunb (max N₀ 1)
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hmin' : AllMaximalCliquesAtLeast G ((a / 2) * (n : ℝ)) := by
    intro s hs
    have h1 := hmin s hs
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hupper := hN₀ n hnN₀ G hmin'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  nlinarith

/-! ### Section 2: Finite Probability, Product Spaces & Permutation Monotone Coupling -/

/-- Exact Bernoulli(`p`) probability weight of a subset `S ⊆ α` on a finite type `α`. -/
def bernoulliWeight {α : Type*} [Fintype α] (p : ℝ) (S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (Fintype.card α - S.card)

lemma bernoulliWeight_nonneg {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) : 0 ≤ bernoulliWeight p S :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem bernoulli_mgf_eq {α : Type*} [Fintype α] (p t : ℝ) :
    ∑ S : Finset α, bernoulliWeight p S * t ^ S.card =
      (1 - p + p * t) ^ Fintype.card α := by
  classical
  have h1 : ∀ S : Finset α, bernoulliWeight p S * t ^ S.card =
      (p * t) ^ S.card * (1 - p) ^ (Fintype.card α - S.card) := by
    intro S; unfold bernoulliWeight; rw [mul_pow]; ring
  simp_rw [h1]
  have hpow : ∑ S ∈ (Finset.univ : Finset α).powerset,
      (p * t) ^ S.card * (1 - p) ^ (Fintype.card α - S.card) =
      (p * t + (1 - p)) ^ Fintype.card α := by
    have hprod := Finset.prod_add (fun _ : α => p * t) (fun _ : α => 1 - p) (Finset.univ : Finset α)
    rw [Finset.prod_const, Finset.card_univ] at hprod
    rw [hprod]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const, Finset.prod_const]
    have hcard : (Finset.univ \ S).card = Fintype.card α - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rw [hcard]
  have hpow_univ : (Finset.univ : Finset α).powerset = Finset.univ := by ext S; simp
  rw [hpow_univ] at hpow
  rw [hpow]; ring

theorem bernoulli_sum_eq_one {α : Type*} [Fintype α] (p : ℝ) :
    ∑ S : Finset α, bernoulliWeight p S = 1 := by
  have h := bernoulli_mgf_eq (α := α) p 1
  simp only [one_pow, mul_one, sub_add_cancel] at h
  exact h

theorem bernoulli_chernoff_upper {α : Type*} [Fintype α] {p t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 1 ≤ t) (k : ℕ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset α => k ≤ S.card), bernoulliWeight p S ≤
      (1 - p + p * t) ^ Fintype.card α / t ^ k := by
  have ht_pos : 0 < t := by linarith
  have htk_pos : 0 < t ^ k := pow_pos ht_pos k
  rw [le_div_iff₀ htk_pos, Finset.sum_mul]
  calc ∑ S ∈ Finset.univ.filter (fun S : Finset α => k ≤ S.card), bernoulliWeight p S * t ^ k
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset α => k ≤ S.card),
          bernoulliWeight p S * t ^ S.card := by
        refine Finset.sum_le_sum fun S hS => ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Finset.mem_filter.mp hS).2)
          (bernoulliWeight_nonneg hp0 hp1 S)
    _ ≤ ∑ S : Finset α, bernoulliWeight p S * t ^ S.card := by
        refine Finset.sum_le_univ_sum_of_nonneg fun S => ?_
        exact mul_nonneg (bernoulliWeight_nonneg hp0 hp1 S) (pow_nonneg (le_of_lt ht_pos) _)
    _ = (1 - p + p * t) ^ Fintype.card α := bernoulli_mgf_eq p t

lemma exists_of_sum_lt {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {c : ℝ}
    (hsum : ∑ ω : Ω, f ω < (Fintype.card Ω : ℝ) * c) :
    ∃ ω : Ω, f ω < c := by
  by_contra hall
  push Not at hall
  have hge : (Fintype.card Ω : ℝ) * c ≤ ∑ ω : Ω, f ω := by
    calc (Fintype.card Ω : ℝ) * c = ∑ _ω : Ω, c := by simp
      _ ≤ ∑ ω : Ω, f ω := Finset.sum_le_sum fun ω _ => hall ω
  linarith

lemma choose_le_three_mul_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose n k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdesc : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hfact : ∀ j : ℕ, ((j : ℝ) / 3) ^ j ≤ (Nat.factorial j : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      by_cases hj : j = 0
      · subst hj; norm_num
      · have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
        have h1 : ((j + 1 : ℕ) : ℝ) ^ j / (j : ℝ) ^ j ≤ 3 := by
          rw [← div_pow]
          have heq : ((j + 1 : ℕ) : ℝ) / (j : ℝ) = 1 + 1 / (j : ℝ) := by push_cast; field_simp
          rw [heq]
          have hexp : (1 + 1 / (j : ℝ)) ^ j ≤ Real.exp 1 := by
            have hle : 1 + 1 / (j : ℝ) ≤ Real.exp (1 / (j : ℝ)) := by
              linarith [Real.add_one_le_exp (1 / (j : ℝ))]
            calc (1 + 1 / (j : ℝ)) ^ j
                ≤ (Real.exp (1 / (j : ℝ))) ^ j := pow_le_pow_left₀ (by positivity) hle j
              _ = Real.exp ((j : ℝ) * (1 / (j : ℝ))) := (Real.exp_nat_mul _ j).symm
              _ = Real.exp 1 := by congr 1; field_simp
          linarith [Real.exp_one_lt_d9]
        have hstep : (((j + 1 : ℕ) : ℝ) / 3) ^ (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * ((j : ℝ) / 3) ^ j := by
          rw [pow_succ, div_pow, div_pow]
          have hjp : (0 : ℝ) < (j : ℝ) ^ j := pow_pos hj_pos j
          have hnum : ((j + 1 : ℕ) : ℝ) ^ j ≤ 3 * (j : ℝ) ^ j := (div_le_iff₀ hjp).mp h1
          have h3jpos : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
          calc ((j + 1 : ℕ) : ℝ) ^ j / 3 ^ j * (((j + 1 : ℕ) : ℝ) / 3)
              ≤ (3 * (j : ℝ) ^ j) / 3 ^ j * (((j + 1 : ℕ) : ℝ) / 3) := by gcongr
            _ = ((j + 1 : ℕ) : ℝ) * ((j : ℝ) ^ j / 3 ^ j) := by ring
        have hfac_succ : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfac_succ]
        exact le_trans hstep (mul_le_mul_of_nonneg_left ih (by positivity))
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdescR : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hdesc
  have h1 : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := (le_div_iff₀ hfact_pos).mpr hdescR
  have h2 : ((k : ℝ) / 3) ^ k ≤ (Nat.factorial k : ℝ) := hfact k
  have hk3_pos : (0 : ℝ) < ((k : ℝ) / 3) ^ k := by positivity
  calc (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := h1
    _ ≤ (n : ℝ) ^ k / ((k : ℝ) / 3) ^ k :=
        div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg n) k) hk3_pos h2
    _ = (3 * (n : ℝ) / (k : ℝ)) ^ k := by rw [← div_pow]; congr 1; field_simp

/-- Independent product space exact marginal for a conjunction of coordinate events. -/
lemma indep_prod_all_bad_eq {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (hw_sum : ∀ i, ∑ x : Ω i, w i x = 1)
    (Bad : ∀ i, Ω i → Prop) [∀ i, DecidablePred (Bad i)]
    (T : Finset I) :
    ∑ f ∈ Finset.univ.filter (fun f : ∀ i, Ω i => ∀ i ∈ T, Bad i (f i)), (∏ i : I, w i (f i)) =
      ∏ i ∈ T, (∑ x ∈ Finset.univ.filter (Bad i), w i x) := by
  classical
  let g (i : I) (x : Ω i) : ℝ := if i ∈ T then (if Bad i x then w i x else 0) else w i x
  have hterm : ∀ f : ∀ i, Ω i,
      (if ∀ i ∈ T, Bad i (f i) then ∏ i : I, w i (f i) else 0) = ∏ i : I, g i (f i) := by
    intro f
    by_cases h : ∀ i ∈ T, Bad i (f i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [g]
      by_cases hi : i ∈ T
      · simp [hi, h i hi]
      · simp [hi]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨i₀, hi₀, hnot⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [g, hi₀, hnot]
  rw [Finset.sum_filter]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsplit : ∏ i : I, ∑ x : Ω i, g i x =
      (∏ i ∈ T, ∑ x : Ω i, g i x) * (∏ i ∈ Finset.univ \ T, ∑ x : Ω i, g i x) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    congr 1; exact (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
  rw [hsplit]
  have h1 : ∏ i ∈ T, ∑ x : Ω i, g i x = ∏ i ∈ T, ∑ x ∈ Finset.univ.filter (Bad i), w i x := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [g, hi, Finset.sum_filter]
  have h2 : ∏ i ∈ Finset.univ \ T, ∑ x : Ω i, g i x = 1 := by
    calc ∏ i ∈ Finset.univ \ T, ∑ x : Ω i, g i x
        = ∏ _i ∈ Finset.univ \ T, (1 : ℝ) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hnot : i ∉ T := (Finset.mem_sdiff.mp hi).2
          simp [g, hnot, hw_sum i]
      _ = 1 := Finset.prod_const_one
  rw [h1, h2, mul_one]

/-- Generic independent product space tail bound: if `I` independent coordinates each fail with
probability at most `q`, then the probability that at least `k` coordinates fail is at most
`Nat.choose |I| k * q^k`. -/
theorem indep_prod_bad_count_le {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (hw_nn : ∀ i x, 0 ≤ w i x) (hw_sum : ∀ i, ∑ x : Ω i, w i x = 1)
    (Bad : ∀ i, Ω i → Prop) [∀ i, DecidablePred (Bad i)]
    {q : ℝ} (hq_nn : 0 ≤ q)
    (hbad_le : ∀ i : I, ∑ x ∈ Finset.univ.filter (Bad i), w i x ≤ q)
    (k : ℕ) :
    ∑ f ∈ Finset.univ.filter (fun f : ∀ i, Ω i =>
        k ≤ (Finset.univ.filter (fun i : I => Bad i (f i))).card), (∏ i : I, w i (f i)) ≤
      (Nat.choose (Fintype.card I) k : ℝ) * q ^ k := by
  classical
  let Ksets : Finset (Finset I) := (Finset.univ : Finset I).powersetCard k
  have hprod_nn : ∀ f : ∀ i, Ω i, 0 ≤ ∏ i : I, w i (f i) := fun f =>
    Finset.prod_nonneg fun i _ => hw_nn i (f i)
  have h1 : ∑ f ∈ Finset.univ.filter (fun f : ∀ i, Ω i =>
      k ≤ (Finset.univ.filter (fun i : I => Bad i (f i))).card), (∏ i : I, w i (f i)) ≤
      ∑ f ∈ Finset.univ.filter (fun f : ∀ i, Ω i =>
        k ≤ (Finset.univ.filter (fun i : I => Bad i (f i))).card),
        ∑ T ∈ Ksets, if ∀ i ∈ T, Bad i (f i) then ∏ i : I, w i (f i) else 0 := by
    refine Finset.sum_le_sum fun f hf => ?_
    have hk : k ≤ (Finset.univ.filter (fun i : I => Bad i (f i))).card := (Finset.mem_filter.mp hf).2
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk
    have hTK : T ∈ Ksets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
    have hallT : ∀ i ∈ T, Bad i (f i) := fun i hi => (Finset.mem_filter.mp (hTsub hi)).2
    calc ∏ i : I, w i (f i)
        = (if ∀ i ∈ T, Bad i (f i) then ∏ i : I, w i (f i) else 0) := (ite_eq_left_of_eq_true _ _ (eq_true hallT)).symm
      _ ≤ ∑ T' ∈ Ksets, if ∀ i ∈ T', Bad i (f i) then ∏ i : I, w i (f i) else 0 := by
          refine Finset.single_le_sum (f := fun T' : Finset I =>
            if ∀ i ∈ T', Bad i (f i) then ∏ i : I, w i (f i) else 0) (fun T' _ => ?_) hTK
          split_ifs
          · exact hprod_nn f
          · exact le_refl 0
  calc ∑ f ∈ Finset.univ.filter (fun f : ∀ i, Ω i =>
          k ≤ (Finset.univ.filter (fun i : I => Bad i (f i))).card), (∏ i : I, w i (f i))
      ≤ ∑ f ∈ Finset.univ.filter (fun f : ∀ i, Ω i =>
          k ≤ (Finset.univ.filter (fun i : I => Bad i (f i))).card),
          ∑ T ∈ Ksets, if ∀ i ∈ T, Bad i (f i) then ∏ i : I, w i (f i) else 0 := h1
    _ = ∑ T ∈ Ksets, ∑ f ∈ Finset.univ.filter (fun f : ∀ i, Ω i =>
          k ≤ (Finset.univ.filter (fun i : I => Bad i (f i))).card),
          if ∀ i ∈ T, Bad i (f i) then ∏ i : I, w i (f i) else 0 := Finset.sum_comm
    _ ≤ ∑ T ∈ Ksets, ∑ f : ∀ i, Ω i,
          if ∀ i ∈ T, Bad i (f i) then ∏ i : I, w i (f i) else 0 := by
        refine Finset.sum_le_sum fun T _ => ?_
        refine Finset.sum_le_univ_sum_of_nonneg fun f => ?_
        split_ifs
        · exact hprod_nn f
        · exact le_refl 0
    _ = ∑ T ∈ Ksets, ∏ i ∈ T, (∑ x ∈ Finset.univ.filter (Bad i), w i x) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter, indep_prod_all_bad_eq w hw_sum Bad T]
    _ ≤ ∑ T ∈ Ksets, q ^ k := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
        have hprod_le : ∀ S : Finset I, ∏ i ∈ S, (∑ x ∈ Finset.univ.filter (Bad i), w i x) ≤ q ^ S.card := by
          intro S
          induction S using Finset.induction with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hbad_le a) ih
              (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun x _ => hw_nn i x) hq_nn
        simpa [hTcard] using hprod_le T
    _ = (Nat.choose (Fintype.card I) k : ℝ) * q ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hc : Ksets.card = Nat.choose (Fintype.card I) k := by
          rw [Finset.card_powersetCard, Finset.card_univ]
        exact_mod_cast hc

/-- Exact Bernoulli first and second moments, yielding Chebyshev's lower tail:
for `0 ≤ p ≤ 1` and `16 ≤ p * |α|`, `Pr(|S| ≥ k) ≥ 3 / 4` whenever `k ≤ p * |α| / 2`. -/
lemma bernoulli_sum_card {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S : Finset α, bernoulliWeight p S * (S.card : ℝ) = p * (Fintype.card α : ℝ) := by
  classical
  have hcard : ∀ S : Finset α, (S.card : ℝ) = ∑ a : α, if a ∈ S then (1 : ℝ) else 0 := by
    intro S; rw [Finset.sum_boole]; simp
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have heach : ∀ a : α, ∑ S : Finset α, bernoulliWeight p S * (if a ∈ S then (1 : ℝ) else 0) = p := by
    intro a
    have hsum_sup : ∑ S ∈ Finset.univ.filter (fun S : Finset α => ({a} : Finset α) ⊆ S),
        bernoulliWeight p S = p := by
      let Rest : Finset α := Finset.univ \ {a}
      have hbij : Finset.univ.filter (fun S : Finset α => ({a} : Finset α) ⊆ S) =
          Rest.powerset.image (fun U => insert a U) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff,
                   Finset.mem_image, Finset.mem_powerset, Rest]
        constructor
        · intro haS
          refine ⟨S.erase a, ?_, Finset.insert_erase haS⟩
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
            simp only [Finset.mem_singleton]; exact (Finset.mem_erase.mp hx).1⟩
        · rintro ⟨U, _, rfl⟩; exact Finset.mem_insert_self a U
      have hinj : Set.InjOn (fun U => insert a U) (Rest.powerset : Set (Finset α)) := by
        intro U₁ hU₁ U₂ hU₂ heq
        have ha1 : a ∉ U₁ := fun h => by
          have := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₁ h)).2
          simp at this
        have ha2 : a ∉ U₂ := fun h => by
          have := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU₂ h)).2
          simp at this
        have := congrArg (fun S => S.erase a) heq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [hbij, Finset.sum_image hinj]
      have hterm : ∀ U ∈ Rest.powerset,
          bernoulliWeight p (insert a U) = p * (p ^ U.card * (1 - p) ^ (Rest.card - U.card)) := by
        intro U hU
        have haU : a ∉ U := fun h => by
          have := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU h)).2
          simp at this
        have hrc : Rest.card = Fintype.card α - 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]
        unfold bernoulliWeight
        rw [Finset.card_insert_of_notMem haU, pow_succ, hrc, Nat.sub_sub, add_comm 1 U.card]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hrest : ∑ U ∈ Rest.powerset, p ^ U.card * (1 - p) ^ (Rest.card - U.card) = 1 := by
        have hprod := Finset.prod_add (fun _ : α => p) (fun _ : α => 1 - p) Rest
        simp only [add_sub_cancel, Finset.prod_const_one] at hprod
        calc ∑ U ∈ Rest.powerset, p ^ U.card * (1 - p) ^ (Rest.card - U.card)
            = ∑ U ∈ Rest.powerset, (∏ _i ∈ U, p) * ∏ _i ∈ Rest \ U, (1 - p) := by
              refine Finset.sum_congr rfl fun U hU => ?_
              rw [Finset.prod_const, Finset.prod_const,
                  Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]
          _ = 1 := hprod.symm
      rw [hrest, mul_one]
    have hfilt : ∑ S : Finset α, bernoulliWeight p S * (if a ∈ S then (1 : ℝ) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset α => ({a} : Finset α) ⊆ S), bernoulliWeight p S := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by simp
    rw [hfilt, hsum_sup]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma bernoulli_sum_card_sq {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S : Finset α, bernoulliWeight p S * ((S.card : ℝ) ^ 2) =
      p * (Fintype.card α : ℝ) + p ^ 2 * ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
  classical
  -- Use `|S|^2 = ∑ a, 1_{a ∈ S} + ∑ a ≠ b, 1_{a ∈ S ∧ b ∈ S}`.
  have hsq : ∀ S : Finset α, ((S.card : ℝ) ^ 2) =
      (∑ a : α, if a ∈ S then (1 : ℝ) else 0) +
      ∑ a : α, ∑ b ∈ Finset.univ.erase a, if a ∈ S ∧ b ∈ S then (1 : ℝ) else 0 := by
    intro S
    have h1 : (S.card : ℝ) = ∑ a : α, if a ∈ S then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]; simp
    rw [sq, h1, Finset.sum_mul]
    have h2 : ∀ a : α, (if a ∈ S then (1 : ℝ) else 0) * (∑ b : α, if b ∈ S then (1 : ℝ) else 0) =
        (if a ∈ S then (1 : ℝ) else 0) +
        ∑ b ∈ Finset.univ.erase a, if a ∈ S ∧ b ∈ S then (1 : ℝ) else 0 := by
      intro a
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      · split_ifs <;> ring
      · refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp_all
    simp_rw [h2, Finset.sum_add_distrib]
  simp_rw [hsq, mul_add, Finset.sum_add_distrib]
  have hfirst : ∑ S : Finset α, bernoulliWeight p S * (∑ a : α, if a ∈ S then (1 : ℝ) else 0) =
      p * (Fintype.card α : ℝ) := by
    have hcard : ∀ S : Finset α, (∑ a : α, if a ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      intro S; rw [Finset.sum_boole]; simp
    simp_rw [hcard]
    exact bernoulli_sum_card p
  rw [hfirst]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpair : ∀ a : α, ∀ b ∈ Finset.univ.erase a,
      ∑ S : Finset α, bernoulliWeight p S * (if a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) = p ^ 2 := by
    intro a b hb
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    let T : Finset α := {a, b}
    have hTcard : T.card = 2 := Finset.card_pair hab.symm
    let Rest : Finset α := Finset.univ \ T
    have hbij : Finset.univ.filter (fun S : Finset α => T ⊆ S) =
        Rest.powerset.image (fun U => T ∪ U) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                 Finset.mem_powerset, Rest]
      constructor
      · intro hTS
        refine ⟨S \ T, ?_, Finset.union_sdiff_of_subset hTS⟩
        intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · rintro ⟨U, _, rfl⟩; exact Finset.subset_union_left
    have hinj : Set.InjOn (fun U => T ∪ U) (Rest.powerset : Set (Finset α)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      dsimp only at heq
      have hd1 : Disjoint T U₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
      have hd2 : Disjoint T U₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
      ext x
      constructor
      · intro hx
        have hmem : x ∈ T ∪ U₂ := by rw [← heq]; exact Finset.mem_union_right T hx
        rcases Finset.mem_union.mp hmem with hxT | hx2
        · exact (Finset.disjoint_left.mp hd1 hxT hx).elim
        · exact hx2
      · intro hx
        have hmem : x ∈ T ∪ U₁ := by rw [heq]; exact Finset.mem_union_right T hx
        rcases Finset.mem_union.mp hmem with hxT | hx1
        · exact (Finset.disjoint_left.mp hd2 hxT hx).elim
        · exact hx1
    have hfilt : ∑ S : Finset α, bernoulliWeight p S * (if a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset α => T ⊆ S), bernoulliWeight p S := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by
        simp [T, Finset.insert_subset_iff]
    rw [hfilt, hbij, Finset.sum_image hinj]
    have hterm : ∀ U ∈ Rest.powerset,
        bernoulliWeight p (T ∪ U) = p ^ 2 * (p ^ U.card * (1 - p) ^ (Rest.card - U.card)) := by
      intro U hU
      have hd : Disjoint T U := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU)
      have hrc : Rest.card = Fintype.card α - 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hTcard]
      unfold bernoulliWeight
      rw [Finset.card_union_of_disjoint hd, hTcard, pow_add, hrc, Nat.sub_sub]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hrest : ∑ U ∈ Rest.powerset, p ^ U.card * (1 - p) ^ (Rest.card - U.card) = 1 := by
      have hprod := Finset.prod_add (fun _ : α => p) (fun _ : α => 1 - p) Rest
      simp only [add_sub_cancel, Finset.prod_const_one] at hprod
      calc ∑ U ∈ Rest.powerset, p ^ U.card * (1 - p) ^ (Rest.card - U.card)
          = ∑ U ∈ Rest.powerset, (∏ _i ∈ U, p) * ∏ _i ∈ Rest \ U, (1 - p) := by
            refine Finset.sum_congr rfl fun U hU => ?_
            rw [Finset.prod_const, Finset.prod_const,
                Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]
        _ = 1 := hprod.symm
    rw [hrest, mul_one]
  calc ∑ a : α, ∑ S : Finset α, ∑ b ∈ Finset.univ.erase a,
        bernoulliWeight p S * (if a ∈ S ∧ b ∈ S then (1 : ℝ) else 0)
      = ∑ a : α, ∑ b ∈ Finset.univ.erase a,
          ∑ S : Finset α, bernoulliWeight p S * (if a ∈ S ∧ b ∈ S then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : α, ∑ _b ∈ Finset.univ.erase a, p ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hpair a b hb
    _ = p ^ 2 * ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
        by_cases h0 : Fintype.card α = 0
        · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
          simp
        · have h1 : 1 ≤ Fintype.card α := Nat.pos_of_ne_zero h0
          have he : ∀ a : α, (Finset.univ.erase a).card = Fintype.card α - 1 := fun a => by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
          simp_rw [Finset.sum_const, he, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Nat.cast_sub h1, Nat.cast_one]
          ring

/-- Chebyshev lower tail for Bernoulli(`p`) cardinality: for `0 ≤ p ≤ 1`, `16 ≤ p * |α|`,
and `(k : ℝ) ≤ p * |α| / 2`, we have `3 / 4 ≤ Pr(|S| ≥ k)`. -/
theorem chebyshev_bernoulli_lower_tail {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmu : 16 ≤ p * (Fintype.card α : ℝ))
    {k : ℕ} (hk : (k : ℝ) ≤ p * (Fintype.card α : ℝ) / 2) :
    (3 / 4 : ℝ) ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset α => k ≤ S.card), bernoulliWeight p S := by
  classical
  set μ : ℝ := p * (Fintype.card α : ℝ)
  have hvar : ∑ S : Finset α, bernoulliWeight p S * ((S.card : ℝ) - μ) ^ 2 = μ * (1 - p) := by
    have hexp : ∀ S : Finset α,
        bernoulliWeight p S * ((S.card : ℝ) - μ) ^ 2 =
        bernoulliWeight p S * (S.card : ℝ) ^ 2 - 2 * μ * (bernoulliWeight p S * (S.card : ℝ)) +
          μ ^ 2 * bernoulliWeight p S := fun S => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [bernoulli_sum_card_sq, bernoulli_sum_card, bernoulli_sum_eq_one]
    dsimp only [μ]
    ring
  let Bad := Finset.univ.filter (fun S : Finset α => S.card < k)
  let Good := Finset.univ.filter (fun S : Finset α => k ≤ S.card)
  have hpart : ∑ S ∈ Bad, bernoulliWeight p S + ∑ S ∈ Good, bernoulliWeight p S = 1 := by
    have hdisj : Disjoint Bad Good := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : Bad ∪ Good = Finset.univ := by
      ext S; simp only [Bad, Good, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge S.card k)
    rw [← Finset.sum_union hdisj, hunion, bernoulli_sum_eq_one]
  have hmarkov : (μ / 2) ^ 2 * ∑ S ∈ Bad, bernoulliWeight p S ≤ μ * (1 - p) := by
    rw [Finset.mul_sum]
    calc ∑ S ∈ Bad, (μ / 2) ^ 2 * bernoulliWeight p S
        ≤ ∑ S ∈ Bad, bernoulliWeight p S * ((S.card : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hlt : (S.card : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
          have hgap : μ / 2 ≤ μ - (S.card : ℝ) := by linarith
          have hsq : (μ / 2) ^ 2 ≤ ((S.card : ℝ) - μ) ^ 2 := by nlinarith
          have hw := bernoulliWeight_nonneg hp0 hp1 S
          nlinarith
      _ ≤ ∑ S : Finset α, bernoulliWeight p S * ((S.card : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_univ_sum_of_nonneg fun S =>
            mul_nonneg (bernoulliWeight_nonneg hp0 hp1 S) (sq_nonneg _)
      _ = μ * (1 - p) := hvar
  have hbad_le : ∑ S ∈ Bad, bernoulliWeight p S ≤ 1 / 4 := by
    have h1 : μ * (1 - p) ≤ μ := by nlinarith
    have h2 : (μ / 2) ^ 2 * ∑ S ∈ Bad, bernoulliWeight p S ≤ μ := le_trans hmarkov h1
    have hμpos : 0 < μ := by linarith
    have h4 : (4 : ℝ) * μ ≤ (μ / 2) ^ 2 := by nlinarith
    nlinarith [Finset.sum_nonneg (s := Bad) (fun S _ => bernoulliWeight_nonneg hp0 hp1 S)]
  linarith

/-- Adjacent subset-size average monotonicity on `Finset α`: if `g : Finset α → ℝ` is monotone
with respect to inclusion, then the uniform average over `k`-element subsets is `≤` the uniform
average over `(k + 1)`-element subsets (`k < |α|`). -/
lemma powersetCard_avg_mono {α : Type*} [Fintype α] [DecidableEq α]
    {g : Finset α → ℝ} (hg_mono : ∀ S T, S ⊆ T → g S ≤ g T)
    {k : ℕ} (hk : k < Fintype.card α) :
    (∑ S ∈ (Finset.univ : Finset α).powersetCard k, g S) / (Nat.choose (Fintype.card α) k : ℝ) ≤
      (∑ T ∈ (Finset.univ : Finset α).powersetCard (k + 1), g T) /
        (Nat.choose (Fintype.card α) (k + 1) : ℝ) := by
  classical
  set N := Fintype.card α
  let P_k := (Finset.univ : Finset α).powersetCard k
  let P_k1 := (Finset.univ : Finset α).powersetCard (k + 1)
  have hdouble : ((N - k : ℕ) : ℝ) * ∑ S ∈ P_k, g S ≤
      ((k + 1 : ℕ) : ℝ) * ∑ T ∈ P_k1, g T := by
    have hL : ((N - k : ℕ) : ℝ) * ∑ S ∈ P_k, g S =
        ∑ S ∈ P_k, ∑ T ∈ P_k1, if S ⊆ T then g S else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      -- Biject `{T ∈ P_k1 | S ⊆ T}` with `univ \ S` via `a ↦ insert a S`.
      have hbij : P_k1.filter (fun T => S ⊆ T) = (Finset.univ \ S).image (fun a => insert a S) := by
        ext T
        simp only [P_k1, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
                   Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨hTc, hST⟩
          have hne : (T \ S).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset hST]; omega
          obtain ⟨a, ha⟩ := hne
          have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
          have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
          refine ⟨a, ⟨Finset.mem_univ a, haS⟩, ?_⟩
          apply Finset.eq_of_subset_of_card_le
          · exact Finset.insert_subset haT hST
          · rw [Finset.card_insert_of_notMem haS, hSc, hTc]
        · rintro ⟨a, ⟨_, haS⟩, rfl⟩
          exact ⟨by rw [Finset.card_insert_of_notMem haS, hSc], Finset.subset_insert a S⟩
      have hinj : Set.InjOn (fun a => insert a S) ((Finset.univ \ S : Finset α) : Set α) := by
        intro a ha b hb heq
        dsimp only at heq
        have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
        have ha_in : a ∈ insert b S := by rw [← heq]; exact Finset.mem_insert_self a S
        rcases Finset.mem_insert.mp ha_in with rfl | hmem
        · rfl
        · exact (haS hmem).elim
      rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, hSc]
    have hR : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ P_k1, g T =
        ∑ T ∈ P_k1, ∑ S ∈ P_k, if S ⊆ T then g T else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTc : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hbij : P_k.filter (fun S => S ⊆ T) = T.image (fun a => T.erase a) := by
        ext S
        simp only [P_k, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
                   Finset.mem_image]
        constructor
        · rintro ⟨hSc, hST⟩
          have hne : (T \ S).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset hST]; omega
          obtain ⟨a, ha⟩ := hne
          have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
          have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
          refine ⟨a, haT, ?_⟩
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            exact Finset.mem_erase.mpr ⟨fun hxa => haS (hxa ▸ hx), hST hx⟩
          · rw [Finset.card_erase_of_mem haT, hTc, hSc]; omega
        · rintro ⟨a, haT, rfl⟩
          exact ⟨by rw [Finset.card_erase_of_mem haT, hTc]; omega, Finset.erase_subset a T⟩
      have hinj : Set.InjOn (fun a => T.erase a) (T : Set α) := by
        intro a ha b hb heq
        dsimp only at heq
        by_contra hne
        have ha_in : a ∈ T.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
        have ha_out : a ∉ T.erase a := Finset.notMem_erase a T
        have ha_in' : a ∈ T.erase a := by rw [heq]; exact ha_in
        exact ha_out ha_in'
      rw [hbij, Finset.card_image_of_injOn hinj, hTc]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun S _ => ?_
    split_ifs with hST
    · exact hg_mono S T hST
    · exact le_refl 0
  have hck_pos : (0 : ℝ) < (Nat.choose N k : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt hk)
  have hck1_pos : (0 : ℝ) < (Nat.choose N (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt hk)
  have hident : (Nat.choose N k : ℝ) * ((N - k : ℕ) : ℝ) =
      (Nat.choose N (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    have hnat : Nat.choose N k * (N - k) = Nat.choose N (k + 1) * (k + 1) := by
      have h1 := Nat.choose_succ_right_eq N k
      linarith
    exact_mod_cast hnat
  rw [div_le_div_iff₀ hck_pos hck1_pos]
  have hmul : (Nat.choose N k : ℝ) * (((N - k : ℕ) : ℝ) * ∑ S ∈ P_k, g S) ≤
      (Nat.choose N k : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ P_k1, g T) :=
    mul_le_mul_of_nonneg_left hdouble (le_of_lt hck_pos)
  have hLHS : (Nat.choose N k : ℝ) * (((N - k : ℕ) : ℝ) * ∑ S ∈ P_k, g S) =
      ((k + 1 : ℕ) : ℝ) * ((∑ S ∈ P_k, g S) * (Nat.choose N (k + 1) : ℝ)) := by
    rw [← mul_assoc, hident]; ring
  have hRHS : (Nat.choose N k : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ P_k1, g T) =
      ((k + 1 : ℕ) : ℝ) * ((∑ T ∈ P_k1, g T) * (Nat.choose N k : ℝ)) := by ring
  rw [hLHS, hRHS] at hmul
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  exact le_of_mul_le_mul_left hmul hk1_pos

/-- Uniform average of `g (M.image π)` over `π : Equiv.Perm α` equals the uniform average of
`g T` over all `T` with `T.card = M.card`. -/
lemma perm_image_avg_eq_powersetCard_avg {α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset α) (g : Finset α → ℝ) :
    (∑ π : Equiv.Perm α, g (M.image π)) / (Fintype.card (Equiv.Perm α) : ℝ) =
      (∑ T ∈ (Finset.univ : Finset α).powersetCard M.card, g T) /
        (Nat.choose (Fintype.card α) M.card : ℝ) := by
  classical
  let Pk := (Finset.univ : Finset α).powersetCard M.card
  -- For any `T ∈ Pk`, `{π | M.image π = T}` has the same cardinality as `{π | M.image π = M}`.
  have hfib_eq : ∀ T ∈ Pk,
      (Finset.univ.filter (fun π : Equiv.Perm α => M.image π = T)).card =
      (Finset.univ.filter (fun π : Equiv.Perm α => M.image π = M)).card := by
    intro T hT
    have hTc : T.card = M.card := (Finset.mem_powersetCard.mp hT).2
    -- Construct a permutation `σ : Equiv.Perm α` with `M.image σ = T`.
    have hcomp_card : (Finset.univ \ M).card = (Finset.univ \ T).card := by
      rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ,
          Finset.card_univ, hTc]
    let e1 : {x // x ∈ M} ≃ {y // y ∈ T} := Fintype.equivOfCardEq (by simp [hTc])
    let e2 : {x // x ∉ M} ≃ {y // y ∉ T} := Fintype.equivOfCardEq (by
      have hc1 : Fintype.card {x // x ∉ M} = (Finset.univ \ M).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      have hc2 : Fintype.card {y // y ∉ T} = (Finset.univ \ T).card := by
        rw [Fintype.card_subtype]; congr 1; ext y; simp
      rw [hc1, hc2, hcomp_card])
    let σ : Equiv.Perm α := (Equiv.sumCompl (· ∈ M)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
    have hσM : M.image σ = T := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
                   Sum.map_inl, Equiv.sumCompl_apply_inl]
        exact (e1 ⟨x, hx⟩).2
      · intro hy
        refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
        simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).2,
                   Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl,
                   Subtype.coe_eta, Equiv.apply_symm_apply]
    -- Biject `{π | M.image π = T}` with `{π | M.image π = M}` via `π ↦ π.trans σ.symm`.
    refine Finset.card_bij (fun π _ => π.trans σ.symm) ?_ ?_ ?_
    · intro π hπ
      have hπT : M.image π = T := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.coe_trans, ← Finset.image_image, hπT, ← hσM, Finset.image_image]
      simp
    · intro π₁ _ π₂ _ heq
      ext x
      exact σ.symm.injective (Equiv.congr_fun heq x)
    · intro τ hτ
      have hτM : M.image τ = M := (Finset.mem_filter.mp hτ).2
      refine ⟨τ.trans σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext x; simp⟩
      rw [Equiv.coe_trans, ← Finset.image_image, hτM, hσM]
  let stabCard := (Finset.univ.filter (fun π : Equiv.Perm α => M.image π = M)).card
  have hsum_eq : ∑ π : Equiv.Perm α, g (M.image π) = (stabCard : ℝ) * ∑ T ∈ Pk, g T := by
    have hmaps : ∀ π : Equiv.Perm α, M.image π ∈ Pk := fun π =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_image_of_injective M π.injective⟩
    rw [← Finset.sum_fiberwise_of_maps_to (fun π _ => hmaps π), Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hconst : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm α => M.image π = T), g (M.image π) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm α => M.image π = T), g T :=
      Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfib_eq T hT]
  have htot : (Fintype.card (Equiv.Perm α) : ℝ) = (stabCard : ℝ) * (Nat.choose (Fintype.card α) M.card : ℝ) := by
    have h1 := hsum_eq
    have hmaps : ∀ π : Equiv.Perm α, M.image π ∈ Pk := fun π =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_image_of_injective M π.injective⟩
    have hcard_eq : Fintype.card (Equiv.Perm α) = stabCard * Pk.card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm α => M.image π)
        (s := Finset.univ) (t := Pk) (fun π _ => hmaps π)
      rw [Finset.card_univ] at h
      rw [h]
      calc ∑ T ∈ Pk, (Finset.univ.filter (fun π : Equiv.Perm α => M.image π = T)).card
          = ∑ _T ∈ Pk, stabCard := Finset.sum_congr rfl hfib_eq
        _ = Pk.card * stabCard := by rw [Finset.sum_const, smul_eq_mul]
        _ = stabCard * Pk.card := mul_comm _ _
    have hPkc : Pk.card = Nat.choose (Fintype.card α) M.card := by
      rw [Finset.card_powersetCard, Finset.card_univ]
    rw [hPkc] at hcard_eq
    exact_mod_cast hcard_eq
  have hstab_pos : (0 : ℝ) < (stabCard : ℝ) := by
    have hmem : Equiv.refl α ∈ Finset.univ.filter (fun π : Equiv.Perm α => M.image π = M) := by
      simp
    exact_mod_cast Finset.card_pos.mpr ⟨Equiv.refl α, hmem⟩
  rw [hsum_eq, htot]
  exact mul_div_mul_left _ _ (ne_of_gt hstab_pos)

/-- Section 2 (Permutation Observation — Full Proof on `Equiv.Perm (Fin U) × Equiv.Perm (Fin U)`):
For any monotone bad event `Bad : Finset (Fin U) → Finset (Fin U) → Prop` whose independent
Bernoulli(`p`) probability is at most `B`, if `0 ≤ p ≤ 1`, `16 ≤ p * U`, and
`ML.card, MR.card ≤ p * U / 2`, then over uniform `(πL, πR) : Perm (Fin U) × Perm (Fin U)`
the probability of `Bad (ML.image πL) (MR.image πR)` is at most `2 * B`. -/
theorem perm_placement_fail_prob_le {U : ℕ} {p B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmu : 16 ≤ p * (U : ℝ))
    (Bad : Finset (Fin U) → Finset (Fin U) → Prop) [∀ S₁, DecidablePred (Bad S₁)]
    (hBad_mono : ∀ S₁ T₁ S₂ T₂, S₁ ⊆ T₁ → S₂ ⊆ T₂ → Bad S₁ S₂ → Bad T₁ T₂)
    (hBern : ∑ S₁ : Finset (Fin U), ∑ S₂ : Finset (Fin U),
      bernoulliWeight p S₁ * bernoulliWeight p S₂ * (if Bad S₁ S₂ then (1 : ℝ) else 0) ≤ B)
    (ML MR : Finset (Fin U))
    (hML : (ML.card : ℝ) ≤ p * (U : ℝ) / 2) (hMR : (MR.card : ℝ) ≤ p * (U : ℝ) / 2) :
    (∑ π : Equiv.Perm (Fin U) × Equiv.Perm (Fin U),
      (if Bad (ML.image π.1) (MR.image π.2) then (1 : ℝ) else 0)) /
      (Fintype.card (Equiv.Perm (Fin U) × Equiv.Perm (Fin U)) : ℝ) ≤ 2 * B := by
  classical
  let ind (S₁ S₂ : Finset (Fin U)) : ℝ := if Bad S₁ S₂ then 1 else 0
  have hind_nn : ∀ S₁ S₂, 0 ≤ ind S₁ S₂ := fun S₁ S₂ => by dsimp [ind]; split_ifs <;> norm_num
  have hind_mono : ∀ S₁ T₁ S₂ T₂, S₁ ⊆ T₁ → S₂ ⊆ T₂ → ind S₁ S₂ ≤ ind T₁ T₂ := by
    intro S₁ T₁ S₂ T₂ h1 h2
    dsimp [ind]
    split_ifs with hb1 hb2
    · exact le_refl 1
    · exact (hb2 (hBad_mono S₁ T₁ S₂ T₂ h1 h2 hb1)).elim
    · norm_num
    · exact le_refl 0
  let f (k₁ k₂ : ℕ) : ℝ :=
    (∑ S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₁,
      ∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₂, ind S₁ S₂) /
      ((Nat.choose U k₁ : ℝ) * (Nat.choose U k₂ : ℝ))
  have hf_nn : ∀ k₁ k₂, 0 ≤ f k₁ k₂ := fun k₁ k₂ => by
    apply div_nonneg
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hind_nn _ _
    · positivity
  -- Step 1: Uniform permutation average equals `f ML.card MR.card`.
  have hperm_eq : (∑ π : Equiv.Perm (Fin U) × Equiv.Perm (Fin U),
      ind (ML.image π.1) (MR.image π.2)) /
      (Fintype.card (Equiv.Perm (Fin U) × Equiv.Perm (Fin U)) : ℝ) = f ML.card MR.card := by
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
    have hdiv : ∀ (a b c : ℝ), a / (b * c) = (a / b) / c := fun a b c => by rw [div_div]
    rw [hdiv, Finset.sum_div]
    have hinner : ∀ π₁ : Equiv.Perm (Fin U),
        (∑ π₂ : Equiv.Perm (Fin U), ind (ML.image π₁) (MR.image π₂)) /
          (Fintype.card (Equiv.Perm (Fin U)) : ℝ) =
        (∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard MR.card, ind (ML.image π₁) S₂) /
          (Nat.choose U MR.card : ℝ) := by
      intro π₁
      simpa [Fintype.card_fin] using perm_image_avg_eq_powersetCard_avg MR (fun S₂ => ind (ML.image π₁) S₂)
    -- Rewrite via swapping sums cleanly:
    have hswap : (∑ x : Equiv.Perm (Fin U), ∑ y : Equiv.Perm (Fin U), ind (ML.image x) (MR.image y)) /
        (Fintype.card (Equiv.Perm (Fin U)) : ℝ) / (Fintype.card (Equiv.Perm (Fin U)) : ℝ) =
        (∑ x : Equiv.Perm (Fin U), (∑ y : Equiv.Perm (Fin U), ind (ML.image x) (MR.image y)) /
          (Fintype.card (Equiv.Perm (Fin U)) : ℝ)) / (Fintype.card (Equiv.Perm (Fin U)) : ℝ) := by
      rw [← Finset.sum_div]
    rw [← Finset.sum_div, hswap]
    simp_rw [hinner]
    rw [← Finset.sum_div, div_right_comm]
    have houter := perm_image_avg_eq_powersetCard_avg ML
      (fun S₁ => ∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard MR.card, ind S₁ S₂)
    simp only [Fintype.card_fin] at houter
    rw [houter, div_div]
  -- Step 2: `f` is monotone in both arguments on `0..U`.
  have hf_mono1 : ∀ a₁ a₂ b, a₁ ≤ a₂ → a₂ ≤ U → f a₁ b ≤ f a₂ b := by
    intro a₁ a₂ b h12 ha2
    induction h12 with
    | refl => exact le_refl _
    | @step m hm ih =>
      have hm_lt : m < U := by omega
      have hstep : f m b ≤ f (m + 1) b := by
        dsimp only [f]
        rw [← div_div, ← div_div]
        by_cases hb : U < b
        · simp [Nat.choose_eq_zero_of_lt hb]
        · push Not at hb
          have hcb_pos : (0 : ℝ) < (Nat.choose U b : ℝ) := by exact_mod_cast Nat.choose_pos hb
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hcb_pos)
          have hmono := powersetCard_avg_mono (α := Fin U)
            (g := fun S₁ => ∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard b, ind S₁ S₂)
            (fun S₁ T₁ hST => Finset.sum_le_sum fun S₂ _ => hind_mono S₁ T₁ S₂ S₂ hST (Finset.Subset.refl _))
            (by simpa [Fintype.card_fin] using hm_lt)
          simpa [Fintype.card_fin] using hmono
      exact le_trans (ih (by omega)) hstep
  have hf_mono2 : ∀ a b₁ b₂, b₁ ≤ b₂ → b₂ ≤ U → f a b₁ ≤ f a b₂ := by
    intro a b₁ b₂ h12 hb2
    induction h12 with
    | refl => exact le_refl _
    | @step m hm ih =>
      have hm_lt : m < U := by omega
      have hstep : f a m ≤ f a (m + 1) := by
        dsimp only [f]
        have hswap : ∀ k, (∑ S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard a,
            ∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard k, ind S₁ S₂) /
            ((Nat.choose U a : ℝ) * (Nat.choose U k : ℝ)) =
            ((∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard k,
              ∑ S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard a, ind S₁ S₂) /
              (Nat.choose U k : ℝ)) / (Nat.choose U a : ℝ) := fun k => by
          rw [Finset.sum_comm, div_div, mul_comm]
        rw [hswap m, hswap (m + 1)]
        by_cases ha : U < a
        · simp [Nat.choose_eq_zero_of_lt ha]
        · push Not at ha
          have hca_pos : (0 : ℝ) < (Nat.choose U a : ℝ) := by exact_mod_cast Nat.choose_pos ha
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hca_pos)
          have hmono := powersetCard_avg_mono (α := Fin U)
            (g := fun S₂ => ∑ S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard a, ind S₁ S₂)
            (fun S₂ T₂ hST => Finset.sum_le_sum fun S₁ _ => hind_mono S₁ S₁ S₂ T₂ (Finset.Subset.refl _) hST)
            (by simpa [Fintype.card_fin] using hm_lt)
          simpa [Fintype.card_fin] using hmono
      exact le_trans (ih (by omega)) hstep
  -- Step 3: Exact Bernoulli expectation identity: `E[f(|S₁|, |S₂|)] = E[ind(S₁, S₂)]`.
  have hE_eq : ∑ S₁ : Finset (Fin U), ∑ S₂ : Finset (Fin U),
      bernoulliWeight p S₁ * bernoulliWeight p S₂ * f S₁.card S₂.card =
      ∑ S₁ : Finset (Fin U), ∑ S₂ : Finset (Fin U),
        bernoulliWeight p S₁ * bernoulliWeight p S₂ * ind S₁ S₂ := by
    let wfun (k : ℕ) : ℝ := p ^ k * (1 - p) ^ (U - k)
    have hw_eq : ∀ S : Finset (Fin U), bernoulliWeight p S = wfun S.card := fun S => by
      simp [bernoulliWeight, wfun, Fintype.card_fin]
    -- Group both sides by `k₁ = S₁.card`, `k₂ = S₂.card` in `Finset.range (U + 1)`.
    have hsplit_sum : ∀ (F : Finset (Fin U) → ℝ),
        ∑ S : Finset (Fin U), F S =
        ∑ k ∈ Finset.range (U + 1), ∑ S ∈ (Finset.univ : Finset (Fin U)).powersetCard k, F S := by
      intro F
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (U + 1))
        (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp [Finset.mem_powersetCard]
    rw [hsplit_sum, hsplit_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk₁_le : k₁ ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    simp_rw [hsplit_sum (F := fun S₂ => _)]
    rw [Finset.sum_comm]
    symm; rw [Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have hk₂_le : k₂ ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
    have hL : ∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₂,
        ∑ S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₁,
          bernoulliWeight p S₁ * bernoulliWeight p S₂ * f S₁.card S₂.card =
        wfun k₁ * wfun k₂ * ((Nat.choose U k₁ : ℝ) * (Nat.choose U k₂ : ℝ)) * f k₁ k₂ := by
      have hterm : ∀ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₂,
          ∀ S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₁,
            bernoulliWeight p S₁ * bernoulliWeight p S₂ * f S₁.card S₂.card =
            wfun k₁ * wfun k₂ * f k₁ k₂ := by
        intro S₂ h2 S₁ h1
        rw [hw_eq S₁, hw_eq S₂, (Finset.mem_powersetCard.mp h1).2, (Finset.mem_powersetCard.mp h2).2]
      calc ∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₂,
            ∑ S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₁,
              bernoulliWeight p S₁ * bernoulliWeight p S₂ * f S₁.card S₂.card
          = ∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₂,
              ∑ _S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₁, wfun k₁ * wfun k₂ * f k₁ k₂ :=
            Finset.sum_congr rfl fun S₂ h2 => Finset.sum_congr rfl fun S₁ h1 => hterm S₂ h2 S₁ h1
        _ = ((Finset.univ : Finset (Fin U)).powersetCard k₂).card *
              (((Finset.univ : Finset (Fin U)).powersetCard k₁).card * (wfun k₁ * wfun k₂ * f k₁ k₂)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = wfun k₁ * wfun k₂ * ((Nat.choose U k₁ : ℝ) * (Nat.choose U k₂ : ℝ)) * f k₁ k₂ := by
            simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; ring
    have hR : ∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₂,
        ∑ S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₁,
          bernoulliWeight p S₁ * bernoulliWeight p S₂ * ind S₁ S₂ =
        wfun k₁ * wfun k₂ * ∑ S₁ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₁,
          ∑ S₂ ∈ (Finset.univ : Finset (Fin U)).powersetCard k₂, ind S₁ S₂ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₁ h1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₂ h2 => ?_
      rw [hw_eq S₁, hw_eq S₂, (Finset.mem_powersetCard.mp h1).2, (Finset.mem_powersetCard.mp h2).2]
    rw [Finset.sum_comm, hL, Finset.sum_comm, hR]
    dsimp only [f]
    have hc1 : (0 : ℝ) < (Nat.choose U k₁ : ℝ) := by exact_mod_cast Nat.choose_pos hk₁_le
    have hc2 : (0 : ℝ) < (Nat.choose U k₂ : ℝ) := by exact_mod_cast Nat.choose_pos hk₂_le
    have hne : (Nat.choose U k₁ : ℝ) * (Nat.choose U k₂ : ℝ) ≠ 0 := ne_of_gt (mul_pos hc1 hc2)
    field_simp [hne]
  -- Step 4: Lower-bound `E[f(|S₁|, |S₂|)]` on `{|S₁| ≥ ML.card} × {|S₂| ≥ MR.card}` via Chebyshev!
  rw [hperm_eq]
  let A₁ := Finset.univ.filter (fun S : Finset (Fin U) => ML.card ≤ S.card)
  let A₂ := Finset.univ.filter (fun S : Finset (Fin U) => MR.card ≤ S.card)
  have hA1 : (3 / 4 : ℝ) ≤ ∑ S ∈ A₁, bernoulliWeight p S := by
    have := chebyshev_bernoulli_lower_tail (α := Fin U) hp0 hp1 (by simpa [Fintype.card_fin] using hmu)
      (by simpa [Fintype.card_fin] using hML)
    exact this
  have hA2 : (3 / 4 : ℝ) ≤ ∑ S ∈ A₂, bernoulliWeight p S := by
    have := chebyshev_bernoulli_lower_tail (α := Fin U) hp0 hp1 (by simpa [Fintype.card_fin] using hmu)
      (by simpa [Fintype.card_fin] using hMR)
    exact this
  have hprod_half : (1 / 2 : ℝ) ≤ (∑ S ∈ A₁, bernoulliWeight p S) * (∑ S ∈ A₂, bernoulliWeight p S) := by
    nlinarith
  have hcoup : (∑ S₁ ∈ A₁, bernoulliWeight p S₁) * (∑ S₂ ∈ A₂, bernoulliWeight p S₂) * f ML.card MR.card ≤
      ∑ S₁ : Finset (Fin U), ∑ S₂ : Finset (Fin U),
        bernoulliWeight p S₁ * bernoulliWeight p S₂ * f S₁.card S₂.card := by
    calc (∑ S₁ ∈ A₁, bernoulliWeight p S₁) * (∑ S₂ ∈ A₂, bernoulliWeight p S₂) * f ML.card MR.card
        = ∑ S₁ ∈ A₁, ∑ S₂ ∈ A₂, bernoulliWeight p S₁ * bernoulliWeight p S₂ * f ML.card MR.card := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S₁ _ => by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ S₁ ∈ A₁, ∑ S₂ ∈ A₂, bernoulliWeight p S₁ * bernoulliWeight p S₂ * f S₁.card S₂.card := by
          refine Finset.sum_le_sum fun S₁ hS₁ => Finset.sum_le_sum fun S₂ hS₂ => ?_
          have hw : 0 ≤ bernoulliWeight p S₁ * bernoulliWeight p S₂ :=
            mul_nonneg (bernoulliWeight_nonneg hp0 hp1 S₁) (bernoulliWeight_nonneg hp0 hp1 S₂)
          have h1 : f ML.card MR.card ≤ f S₁.card MR.card :=
            hf_mono1 ML.card S₁.card MR.card (Finset.mem_filter.mp hS₁).2 (by simpa using Finset.card_le_univ S₁)
          have h2 : f S₁.card MR.card ≤ f S₁.card S₂.card :=
            hf_mono2 S₁.card MR.card S₂.card (Finset.mem_filter.mp hS₂).2 (by simpa using Finset.card_le_univ S₂)
          exact mul_le_mul_of_nonneg_left (le_trans h1 h2) hw
      _ ≤ ∑ S₁ ∈ A₁, ∑ S₂ : Finset (Fin U), bernoulliWeight p S₁ * bernoulliWeight p S₂ * f S₁.card S₂.card := by
          refine Finset.sum_le_sum fun S₁ _ => Finset.sum_le_univ_sum_of_nonneg fun S₂ =>
            mul_nonneg (mul_nonneg (bernoulliWeight_nonneg hp0 hp1 S₁) (bernoulliWeight_nonneg hp0 hp1 S₂))
              (hf_nn _ _)
      _ ≤ ∑ S₁ : Finset (Fin U), ∑ S₂ : Finset (Fin U),
            bernoulliWeight p S₁ * bernoulliWeight p S₂ * f S₁.card S₂.card := by
          refine Finset.sum_le_univ_sum_of_nonneg fun S₁ => Finset.sum_nonneg fun S₂ _ =>
            mul_nonneg (mul_nonneg (bernoulliWeight_nonneg hp0 hp1 S₁) (bernoulliWeight_nonneg hp0 hp1 S₂))
              (hf_nn _ _)
  have h1 : (1 / 2 : ℝ) * f ML.card MR.card ≤ B := by
    have := mul_le_mul_of_nonneg_right hprod_half (hf_nn ML.card MR.card)
    linarith [hE_eq, hBern]
  linarith

/-! ### Section 3: Lemma 3 Box Assignment & Hall Matching (Sections 3–4) -/

lemma card_maps_hitting_ge_le {r m : ℕ} (U : Finset (Fin m)) (k : ℕ) (_hk : k ≤ r) :
    (Finset.univ.filter (fun g : Fin r → Fin m =>
      k ≤ (Finset.univ.filter (fun t : Fin r => g t ∈ U)).card)).card ≤
      2 ^ r * U.card ^ k * m ^ (r - k) := by
  classical
  let Bad := Finset.univ.filter (fun g : Fin r → Fin m =>
    k ≤ (Finset.univ.filter (fun t : Fin r => g t ∈ U)).card)
  let Ksub := (Finset.univ : Finset (Fin r)).powersetCard k
  let Piece (T : Finset (Fin r)) := Finset.univ.filter (fun g : Fin r → Fin m => ∀ t ∈ T, g t ∈ U)
  have hsub : Bad ⊆ Ksub.biUnion Piece := by
    intro g hg
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hg).2
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun t ht => (Finset.mem_filter.mp (hTsub ht)).2⟩
  have hpiece_card : ∀ T ∈ Ksub, (Piece T).card = U.card ^ k * m ^ (r - k) := by
    intro T hT
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have hpi : Piece T = Fintype.piFinset (fun t : Fin r => if t ∈ T then U else Finset.univ) := by
      ext g
      simp only [Piece, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h t; split_ifs with ht <;> [exact h t ht; exact Finset.mem_univ _]
      · intro h t ht; specialize h t; simp only [ht, ↓reduceIte] at h; exact h
    rw [hpi, Fintype.card_piFinset]
    have hsplit : ∏ t : Fin r, (if t ∈ T then U else Finset.univ).card =
        (∏ t ∈ T, (if t ∈ T then U else Finset.univ).card) *
        (∏ t ∈ Finset.univ \ T, (if t ∈ T then U else Finset.univ).card) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff]
      congr 1; exact (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
    rw [hsplit]
    have h1 : ∏ t ∈ T, (if t ∈ T then U else Finset.univ).card = U.card ^ k := by
      calc ∏ t ∈ T, (if t ∈ T then U else Finset.univ).card
          = ∏ _t ∈ T, U.card := Finset.prod_congr rfl fun t ht => by simp [ht]
        _ = U.card ^ k := by rw [Finset.prod_const, hTcard]
    have h2 : ∏ t ∈ Finset.univ \ T, (if t ∈ T then U else Finset.univ).card = m ^ (r - k) := by
      calc ∏ t ∈ Finset.univ \ T, (if t ∈ T then U else Finset.univ).card
          = ∏ _t ∈ Finset.univ \ T, m := Finset.prod_congr rfl fun t ht => by
              have hnot : t ∉ T := (Finset.mem_sdiff.mp ht).2; simp [hnot]
        _ = m ^ (r - k) := by
              rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                  Fintype.card_fin, hTcard]
    rw [h1, h2]
  calc Bad.card ≤ (Ksub.biUnion Piece).card := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ Ksub, (Piece T).card := Finset.card_biUnion_le
    _ = Ksub.card * (U.card ^ k * m ^ (r - k)) := by
        rw [Finset.sum_congr rfl hpiece_card, Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ r * (U.card ^ k * m ^ (r - k)) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_le_two_pow r k
    _ = 2 ^ r * U.card ^ k * m ^ (r - k) := by ring

lemma card_assignments_blocks_hit_le {q r m : ℕ} (U : Finset (Fin m)) (B : Finset (Fin q))
    (k : ℕ) (hk : k ≤ r) :
    (Finset.univ.filter (fun f : Fin q → Fin r → Fin m =>
      ∀ b ∈ B, k ≤ (Finset.univ.filter (fun t : Fin r => f b t ∈ U)).card)).card ≤
      (2 ^ r * U.card ^ k * m ^ (r - k)) ^ B.card * (m ^ r) ^ (q - B.card) := by
  classical
  let BadOne := Finset.univ.filter (fun g : Fin r → Fin m =>
    k ≤ (Finset.univ.filter (fun t : Fin r => g t ∈ U)).card)
  have hpi : Finset.univ.filter (fun f : Fin q → Fin r → Fin m =>
      ∀ b ∈ B, k ≤ (Finset.univ.filter (fun t : Fin r => f b t ∈ U)).card) =
      Fintype.piFinset (fun b : Fin q => if b ∈ B then BadOne else Finset.univ) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, BadOne]
    constructor
    · intro h b; split_ifs with hb <;> [exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h b hb⟩; exact Finset.mem_univ _]
    · intro h b hb; specialize h b; simp only [hb, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h
  rw [hpi, Fintype.card_piFinset]
  have hsplit : ∏ b : Fin q, (if b ∈ B then BadOne else Finset.univ).card =
      (∏ b ∈ B, (if b ∈ B then BadOne else Finset.univ).card) *
      (∏ b ∈ Finset.univ \ B, (if b ∈ B then BadOne else Finset.univ).card) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    congr 1; exact (Finset.union_sdiff_of_subset (Finset.subset_univ B)).symm
  rw [hsplit]
  have h1 : ∏ b ∈ B, (if b ∈ B then BadOne else Finset.univ).card = BadOne.card ^ B.card := by
    calc ∏ b ∈ B, (if b ∈ B then BadOne else Finset.univ).card
        = ∏ _b ∈ B, BadOne.card := Finset.prod_congr rfl fun b hb => by simp [hb]
      _ = BadOne.card ^ B.card := Finset.prod_const _
  have h2 : ∏ b ∈ Finset.univ \ B, (if b ∈ B then BadOne else Finset.univ).card = (m ^ r) ^ (q - B.card) := by
    calc ∏ b ∈ Finset.univ \ B, (if b ∈ B then BadOne else Finset.univ).card
        = ∏ _b ∈ Finset.univ \ B, (m ^ r) := Finset.prod_congr rfl fun b hb => by
            have hnot : b ∉ B := (Finset.mem_sdiff.mp hb).2; simp [hnot]
      _ = (m ^ r) ^ (q - B.card) := by
            rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_maps_hitting_ge_le U k hk) _)

theorem lemma3_exists_box_assignment {q r m A : ℕ}
    (hm : 1 ≤ m) (hr : 512 ≤ r) (hr_even : Even r)
    (hqA : q ≤ 2 * A * m) (hAr : A ≤ 16 * r ^ 2) :
    ∃ f : Fin q → Fin r → Fin m,
      ∀ U : Finset (Fin m), U.card ≤ m / 64 →
        (Finset.univ.filter (fun b : Fin q =>
          r / 2 ≤ (Finset.univ.filter (fun t : Fin r => f b t ∈ U)).card)).card ≤
          64 * U.card / r := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let Ω := Fin q → Fin r → Fin m
  have hΩ_card : (Fintype.card Ω : ℝ) = ((m : ℝ) ^ r) ^ q := by
    simp only [Ω, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  let Bad (f : Ω) : Prop :=
    ∃ U : Finset (Fin m), 1 ≤ U.card ∧ U.card ≤ m / 64 ∧
      64 * U.card / r + 1 ≤
        (Finset.univ.filter (fun b : Fin q =>
          r / 2 ≤ (Finset.univ.filter (fun t : Fin r => f b t ∈ U)).card)).card
  suffices hsum_lt : ∑ f : Ω, (if Bad f then (1 : ℝ) else 0) < (Fintype.card Ω : ℝ) * 1 by
    obtain ⟨f, hf⟩ := exists_of_sum_lt hsum_lt
    refine ⟨f, fun U hUle => ?_⟩
    by_cases hUe : U.card = 0
    · have hUempty : U = ∅ := Finset.card_eq_zero.mp hUe
      subst hUempty
      have hfilt : Finset.univ.filter (fun b : Fin q =>
          r / 2 ≤ (Finset.univ.filter (fun t : Fin r => f b t ∈ (∅ : Finset (Fin m)))).card) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, Finset.filter_false, Finset.card_empty, iff_false, not_le]; omega
      rw [hfilt]; simp
    · by_contra hgt; push Not at hgt
      have hbad : Bad f := ⟨U, by omega, hUle, by omega⟩
      simp only [hbad, ↓reduceIte] at hf; linarith
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by rw [hΩ_card]; positivity
  rw [mul_one, ← div_lt_one hΩ_pos]
  let hfun (u : ℕ) : ℕ := 64 * u / r + 1
  have hcount_le : (∑ f : Ω, (if Bad f then (1 : ℝ) else 0)) ≤
      ∑ u ∈ Finset.Icc 1 (m / 64),
        (Nat.choose m u : ℝ) * (Nat.choose q (hfun u) : ℝ) *
          ((2 ^ r * (u : ℝ) ^ (r / 2) * (m : ℝ) ^ (r - r / 2)) ^ hfun u *
           ((m : ℝ) ^ r) ^ (q - hfun u)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnat : (Finset.univ.filter Bad).card ≤
        ∑ u ∈ Finset.Icc 1 (m / 64),
          Nat.choose m u * Nat.choose q (hfun u) *
            ((2 ^ r * u ^ (r / 2) * m ^ (r - r / 2)) ^ hfun u * (m ^ r) ^ (q - hfun u)) := by
      let S_u (u : ℕ) : Finset Ω :=
        ((Finset.univ : Finset (Fin m)).powersetCard u).biUnion fun U =>
          ((Finset.univ : Finset (Fin q)).powersetCard (hfun u)).biUnion fun B =>
            Finset.univ.filter (fun f : Ω =>
              ∀ b ∈ B, r / 2 ≤ (Finset.univ.filter (fun t : Fin r => f b t ∈ U)).card)
      have hsub : Finset.univ.filter Bad ⊆ (Finset.Icc 1 (m / 64)).biUnion S_u := by
        intro f hf
        obtain ⟨U, hU1, hUle, hBge⟩ := (Finset.mem_filter.mp hf).2
        obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hBge
        refine Finset.mem_biUnion.mpr ⟨U.card, Finset.mem_Icc.mpr ⟨hU1, hUle⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBcard⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun b hb => (Finset.mem_filter.mp (hBsub hb)).2⟩
      calc (Finset.univ.filter Bad).card ≤ ((Finset.Icc 1 (m / 64)).biUnion S_u).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ Finset.Icc 1 (m / 64), (S_u u).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ Finset.Icc 1 (m / 64),
              Nat.choose m u * Nat.choose q (hfun u) *
                ((2 ^ r * u ^ (r / 2) * m ^ (r - r / 2)) ^ hfun u * (m ^ r) ^ (q - hfun u)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            calc (S_u u).card
                ≤ ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u,
                    ∑ B ∈ (Finset.univ : Finset (Fin q)).powersetCard (hfun u),
                      (Finset.univ.filter (fun f : Ω =>
                        ∀ b ∈ B, r / 2 ≤ (Finset.univ.filter (fun t : Fin r => f b t ∈ U)).card)).card :=
                  le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
              _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u,
                    ∑ _B ∈ (Finset.univ : Finset (Fin q)).powersetCard (hfun u),
                      ((2 ^ r * u ^ (r / 2) * m ^ (r - r / 2)) ^ hfun u * (m ^ r) ^ (q - hfun u)) := by
                  refine Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun B hB => ?_
                  simpa [(Finset.mem_powersetCard.mp hU).2, (Finset.mem_powersetCard.mp hB).2] using
                    card_assignments_blocks_hit_le U B (r / 2) (Nat.div_le_self r 2)
              _ = Nat.choose m u * Nat.choose q (hfun u) *
                    ((2 ^ r * u ^ (r / 2) * m ^ (r - r / 2)) ^ hfun u * (m ^ r) ^ (q - hfun u)) := by
                  simp only [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
                             Finset.card_univ, Fintype.card_fin]; ring
    exact_mod_cast hnat
  have hterm_le : ∀ u ∈ Finset.Icc 1 (m / 64),
      ((Nat.choose m u : ℝ) * (Nat.choose q (hfun u) : ℝ) *
        ((2 ^ r * (u : ℝ) ^ (r / 2) * (m : ℝ) ^ (r - r / 2)) ^ hfun u *
         ((m : ℝ) ^ r) ^ (q - hfun u))) / (Fintype.card Ω : ℝ) ≤ (1 / 64 : ℝ) ^ u := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hule : u ≤ m / 64 := (Finset.mem_Icc.mp hu).2
    by_cases hhq : q < hfun u
    · rw [Nat.choose_eq_zero_of_lt hhq]; simp
    · push Not at hhq
      set h := hfun u
      have hh1 : 1 ≤ h := Nat.succ_le_succ (Nat.zero_le _)
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
      set z : ℝ := (m : ℝ) / (u : ℝ)
      have hz64 : (64 : ℝ) ≤ z := by
        rw [le_div_iff₀ hu_pos]; exact_mod_cast (by omega : 64 * u ≤ m)
      have hz_pos : 0 < z := by linarith
      obtain ⟨r2, hr2⟩ := hr_even
      have hr_half : r / 2 = r2 := by omega
      have hr_sub2 : r - r2 = r2 := by omega
      have hratio : ((2 ^ r * (u : ℝ) ^ (r / 2) * (m : ℝ) ^ (r - r / 2)) ^ h *
          ((m : ℝ) ^ r) ^ (q - h)) / (Fintype.card Ω : ℝ) = (2 : ℝ) ^ (r * h) / z ^ (r2 * h) := by
        rw [hΩ_card, hr_half, hr_sub2]
        have hmr_pos : (0 : ℝ) < (m : ℝ) ^ r := pow_pos hm_pos r
        have hsplit_q : ((m : ℝ) ^ r) ^ q = ((m : ℝ) ^ r) ^ h * ((m : ℝ) ^ r) ^ (q - h) := by
          rw [← pow_add, Nat.add_sub_of_le hhq]
        rw [hsplit_q, mul_div_mul_right _ _ (ne_of_gt (pow_pos hmr_pos _)), ← div_pow, pow_mul, pow_mul, ← div_pow]
        congr 1
        have hmr2 : (m : ℝ) ^ r = (m : ℝ) ^ r2 * (m : ℝ) ^ r2 := by rw [← pow_add, ← hr2]
        rw [hmr2]; dsimp [z]; rw [div_pow]; field_simp [ne_of_gt hm_pos, ne_of_gt hu_pos]
      rw [mul_div_assoc, hratio]
      have hcm : (Nat.choose m u : ℝ) ≤ z ^ (2 * u) := by
        calc (Nat.choose m u : ℝ) ≤ (3 * (m : ℝ) / (u : ℝ)) ^ u := choose_le_three_mul_div_pow m u hu1
          _ = (3 * z) ^ u := by congr 1; dsimp [z]; ring
          _ ≤ (z * z) ^ u := pow_le_pow_left₀ (by positivity) (by nlinarith) u
          _ = z ^ (2 * u) := by rw [← sq, ← pow_mul]
      have hrh_ge : 64 * u ≤ r * h := by
        have := Nat.lt_div_mul_add (a := 64 * u) (b := r) (by omega)
        dsimp [h, hfun]
        have hmul : r * (64 * u / r + 1) = 64 * u / r * r + r := by ring
        omega
      have hcq : (Nat.choose q h : ℝ) ≤ ((A : ℝ) * (r : ℝ) * z) ^ h := by
        calc (Nat.choose q h : ℝ) ≤ (3 * (q : ℝ) / (h : ℝ)) ^ h := choose_le_three_mul_div_pow q h hh1
          _ ≤ ((A : ℝ) * (r : ℝ) * z) ^ h := by
              refine pow_le_pow_left₀ (by positivity) ?_ h
              rw [div_le_iff₀ hh_pos]
              have hqR : (q : ℝ) ≤ 2 * (A : ℝ) * (m : ℝ) := by exact_mod_cast hqA
              have hrhR : 64 * (u : ℝ) ≤ (r : ℝ) * (h : ℝ) := by exact_mod_cast hrh_ge
              dsimp [z]
              have h1 : (A : ℝ) * (r : ℝ) * ((m : ℝ) / (u : ℝ)) * (h : ℝ) =
                  (A : ℝ) * (m : ℝ) * (((r : ℝ) * (h : ℝ)) / (u : ℝ)) := by ring
              rw [h1]
              have h2 : (64 : ℝ) ≤ (r : ℝ) * (h : ℝ) / (u : ℝ) := (le_div_iff₀ hu_pos).mpr (by linarith)
              have hAm : (0 : ℝ) ≤ (A : ℝ) * (m : ℝ) := by positivity
              nlinarith
      have hAr_pow : (A : ℝ) * (r : ℝ) ≤ (2 : ℝ) ^ (r2 / 4) := by
        have h1 : (A : ℝ) * (r : ℝ) ≤ 16 * (r : ℝ) ^ 3 := by
          have hAR : (A : ℝ) ≤ 16 * (r : ℝ) ^ 2 := by exact_mod_cast hAr
          nlinarith
        have hind : ∀ n : ℕ, 64 ≤ n → 128 * (4 * n + 3) ^ 3 ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base =>
            have h1 : 128 * (4 * 64 + 3) ^ 3 ≤ 2 ^ 7 * (2 ^ 9) ^ 3 := by
              have h4 : (128 : ℕ) = 2 ^ 7 := by decide
              rw [h4]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
            have h5 : 2 ^ 7 * (2 ^ 9) ^ 3 = 2 ^ 34 := by rw [← pow_mul, ← pow_add]
            exact le_trans h1 (h5 ▸ Nat.pow_le_pow_right (by omega) (by omega))
          | succ k hk ih =>
            have hpow3 : (5 * (4 * (k + 1) + 3)) ^ 3 ≤ (6 * (4 * k + 3)) ^ 3 :=
              Nat.pow_le_pow_left (by omega) 3
            have hmul : 125 * (4 * (k + 1) + 3) ^ 3 ≤ 216 * (4 * k + 3) ^ 3 := by
              simpa [mul_pow] using hpow3
            have hstep : (4 * (k + 1) + 3) ^ 3 ≤ 2 * (4 * k + 3) ^ 3 := by omega
            calc 128 * (4 * (k + 1) + 3) ^ 3 ≤ 128 * (2 * (4 * k + 3) ^ 3) := Nat.mul_le_mul_left 128 hstep
              _ = 2 * (128 * (4 * k + 3) ^ 3) := by ring
              _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (k + 1) := by ring
        have hnat_bound : 16 * r ^ 3 ≤ 2 ^ (r2 / 4) := by
          have hcub : 16 * r ^ 3 ≤ 128 * (4 * (r2 / 4) + 3) ^ 3 := by
            have h1 : r ^ 3 ≤ (2 * (4 * (r2 / 4) + 3)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            have h2 : (2 * (4 * (r2 / 4) + 3)) ^ 3 = 8 * (4 * (r2 / 4) + 3) ^ 3 := by ring
            omega
          exact le_trans hcub (hind (r2 / 4) (by omega))
        exact le_trans h1 (by exact_mod_cast hnat_bound)
      have h2_to_z : (2 : ℝ) ^ ((r2 / 4 + r) * h) ≤ z ^ ((r2 / 2) * h) := by
        have h6 : (2 : ℝ) ^ 6 ≤ z := by norm_num; exact hz64
        have hexp : (r2 / 4 + r) * h ≤ 6 * ((r2 / 2) * h) := by
          calc (r2 / 4 + r) * h ≤ (6 * (r2 / 2)) * h := Nat.mul_le_mul_right h (by omega)
            _ = 6 * ((r2 / 2) * h) := by ring
        calc (2 : ℝ) ^ ((r2 / 4 + r) * h) ≤ (2 : ℝ) ^ (6 * ((r2 / 2) * h)) := pow_le_pow_right₀ (by norm_num) hexp
          _ = ((2 : ℝ) ^ 6) ^ ((r2 / 2) * h) := pow_mul 2 6 _
          _ ≤ z ^ ((r2 / 2) * h) := pow_le_pow_left₀ (by positivity) h6 _
      have hcq_2 : (Nat.choose q h : ℝ) ≤ (2 : ℝ) ^ ((r2 / 4) * h) * z ^ h := by
        calc (Nat.choose q h : ℝ) ≤ ((A : ℝ) * (r : ℝ) * z) ^ h := hcq
          _ = ((A : ℝ) * (r : ℝ)) ^ h * z ^ h := mul_pow _ _ h
          _ ≤ ((2 : ℝ) ^ (r2 / 4)) ^ h * z ^ h :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hAr_pow h) (by positivity)
          _ = (2 : ℝ) ^ ((r2 / 4) * h) * z ^ h := by rw [← pow_mul]
      have hnum : (Nat.choose m u : ℝ) * (Nat.choose q h : ℝ) * (2 : ℝ) ^ (r * h) ≤
          z ^ (2 * u + h + (r2 / 2) * h) := by
        calc (Nat.choose m u : ℝ) * (Nat.choose q h : ℝ) * (2 : ℝ) ^ (r * h)
            ≤ z ^ (2 * u) * ((2 : ℝ) ^ ((r2 / 4) * h) * z ^ h) * (2 : ℝ) ^ (r * h) := by gcongr
          _ = z ^ (2 * u + h) * (2 : ℝ) ^ ((r2 / 4 + r) * h) := by rw [pow_add, add_mul, pow_add]; ring
          _ ≤ z ^ (2 * u + h) * z ^ ((r2 / 2) * h) := by gcongr
          _ = z ^ (2 * u + h + (r2 / 2) * h) := (pow_add z _ _).symm
      have hexp_gap : 2 * u + h + (r2 / 2) * h + u ≤ r2 * h := by
        have hr2h : r * h = 2 * (r2 * h) := by rw [hr2]; ring
        have h1 : 32 * u ≤ r2 * h := by omega
        have h2 : 128 * h ≤ (r2 - r2 / 2) * h := Nat.mul_le_mul_right h (by omega)
        have h3 : r2 * h ≤ 2 * ((r2 - r2 / 2) * h) := by
          have := Nat.mul_le_mul_right h (by omega : r2 ≤ 2 * (r2 - r2 / 2)); linarith
        have h4 : (r2 - r2 / 2) * h + (r2 / 2) * h = r2 * h := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hzm_pos : (0 : ℝ) < z ^ (r2 * h) := pow_pos hz_pos _
      calc (Nat.choose m u : ℝ) * (Nat.choose q h : ℝ) * ((2 : ℝ) ^ (r * h) / z ^ (r2 * h))
          = ((Nat.choose m u : ℝ) * (Nat.choose q h : ℝ) * (2 : ℝ) ^ (r * h)) / z ^ (r2 * h) := by ring
        _ ≤ z ^ (2 * u + h + (r2 / 2) * h) / z ^ (r2 * h) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hzm_pos)
        _ ≤ 1 / z ^ u := by
            rw [div_le_div_iff₀ hzm_pos (pow_pos hz_pos u), one_mul, ← pow_add]
            exact pow_le_pow_right₀ (by linarith) hexp_gap
        _ = (1 / z) ^ u := by rw [one_div, one_div, inv_pow]
        _ ≤ (1 / 64 : ℝ) ^ u :=
            pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hz64) u
  calc (∑ f : Ω, (if Bad f then (1 : ℝ) else 0)) / (Fintype.card Ω : ℝ)
      ≤ (∑ u ∈ Finset.Icc 1 (m / 64),
          (Nat.choose m u : ℝ) * (Nat.choose q (hfun u) : ℝ) *
            ((2 ^ r * (u : ℝ) ^ (r / 2) * (m : ℝ) ^ (r - r / 2)) ^ hfun u *
             ((m : ℝ) ^ r) ^ (q - hfun u))) / (Fintype.card Ω : ℝ) :=
        div_le_div_of_nonneg_right hcount_le (le_of_lt hΩ_pos)
    _ = ∑ u ∈ Finset.Icc 1 (m / 64),
          ((Nat.choose m u : ℝ) * (Nat.choose q (hfun u) : ℝ) *
            ((2 ^ r * (u : ℝ) ^ (r / 2) * (m : ℝ) ^ (r - r / 2)) ^ hfun u *
             ((m : ℝ) ^ r) ^ (q - hfun u))) / (Fintype.card Ω : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ u ∈ Finset.Icc 1 (m / 64), (1 / 64 : ℝ) ^ u := Finset.sum_le_sum hterm_le
    _ < 1 := by
        have hgeom : ∀ N : ℕ, ∑ u ∈ Finset.Icc 1 N, (1 / 64 : ℝ) ^ u ≤ 1 / 63 := by
          intro N
          induction N with
          | zero => norm_num
          | succ N ih =>
            have hsum_eq : ∑ u ∈ Finset.Icc 1 (N + 1), (1 / 64 : ℝ) ^ u =
                (1 / 64 : ℝ) + (1 / 64 : ℝ) * ∑ u ∈ Finset.Icc 1 N, (1 / 64 : ℝ) ^ u := by
              rw [Finset.mul_sum]
              have hsplit : Finset.Icc 1 (N + 1) = insert 1 ((Finset.Icc 1 N).image (· + 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
                constructor
                · intro ⟨h1, h2⟩
                  by_cases hx1 : x = 1
                  · exact Or.inl hx1
                  · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
                · rintro (rfl | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
              have hnot1 : 1 ∉ (Finset.Icc 1 N).image (· + 1) := by simp
              rw [hsplit, Finset.sum_insert hnot1,
                  Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
              simp only [pow_succ, pow_zero, one_mul, mul_comm]
            rw [hsum_eq]; linarith
        linarith [hgeom (m / 64)]

theorem section4_hall_box_matching {q r m : ℕ} (hr : 512 ≤ r)
    (box : Fin q → Fin r → Fin m)
    (hLemma3 : ∀ U : Finset (Fin m), U.card ≤ m / 64 →
      (Finset.univ.filter (fun b : Fin q =>
        r / 2 ≤ (Finset.univ.filter (fun t : Fin r => box b t ∈ U)).card)).card ≤
        64 * U.card / r)
    (avail : Fin q → Fin r → Prop) [∀ b, DecidablePred (avail b)]
    (GoodBlocks : Finset (Fin q))
    (hGood_card : GoodBlocks.card ≤ m / 64)
    (hGood_avail : ∀ b ∈ GoodBlocks, r / 2 ≤ (Finset.univ.filter (fun t : Fin r => avail b t)).card) :
    ∃ assign : {b : Fin q // b ∈ GoodBlocks} → Fin m,
      Function.Injective assign ∧
      ∀ b : {b : Fin q // b ∈ GoodBlocks}, ∃ t : Fin r, avail b.1 t ∧ box b.1 t = assign b := by
  classical
  let availBoxes (b : Fin q) : Finset (Fin m) :=
    (Finset.univ.filter (fun t : Fin r => avail b t)).image (box b)
  have hHall : ∀ H ⊆ GoodBlocks, H.card ≤ (H.biUnion availBoxes).card := by
    intro H hHsub
    by_contra hlt; push Not at hlt
    let U : Finset (Fin m) := H.biUnion availBoxes
    have hUle : U.card ≤ m / 64 := le_trans (le_of_lt hlt) (le_trans (Finset.card_le_card hHsub) hGood_card)
    have hH_in_filt : H ⊆ Finset.univ.filter (fun b : Fin q =>
        r / 2 ≤ (Finset.univ.filter (fun t : Fin r => box b t ∈ U)).card) := by
      intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
      have hsub_t : Finset.univ.filter (fun t : Fin r => avail b t) ⊆
          Finset.univ.filter (fun t : Fin r => box b t ∈ U) := fun t ht =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ t,
          Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩⟩
      exact le_trans (hGood_avail b (hHsub hb)) (Finset.card_le_card hsub_t)
    have hle1 : H.card ≤ 64 * U.card / r := le_trans (Finset.card_le_card hH_in_filt) (hLemma3 U hUle)
    have hle2 : 64 * U.card / r ≤ U.card := Nat.div_le_of_le_mul (by
      have := Nat.mul_le_mul_right U.card (by omega : 64 ≤ r); linarith)
    have hlt' : U.card < H.card := hlt
    omega
  let availSub (b : {b : Fin q // b ∈ GoodBlocks}) : Finset (Fin m) := availBoxes b.1
  have hHallSub : ∀ H : Finset {b : Fin q // b ∈ GoodBlocks}, H.card ≤ (H.biUnion availSub).card := by
    intro H
    let H' : Finset (Fin q) := H.map ⟨Subtype.val, Subtype.val_injective⟩
    have hH'sub : H' ⊆ GoodBlocks := fun b hb => by
      obtain ⟨⟨_, hx⟩, _, rfl⟩ := Finset.mem_map.mp hb; exact hx
    have hbi : H.biUnion availSub = H'.biUnion availBoxes := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk, availSub, H']
      constructor
      · rintro ⟨⟨x, hx⟩, hmem, hy⟩; exact ⟨x, ⟨⟨x, hx⟩, hmem, rfl⟩, hy⟩
      · rintro ⟨x, ⟨⟨x', hx'⟩, hmem, rfl⟩, hy⟩; exact ⟨⟨x', hx'⟩, hmem, hy⟩
    rw [(Finset.card_map _).symm, hbi]
    exact hHall H' hH'sub
  obtain ⟨assign, hinj, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective availSub).mp hHallSub
  refine ⟨assign, hinj, fun b => ?_⟩
  obtain ⟨t, ht, hbox⟩ := Finset.mem_image.mp (hmem b)
  exact ⟨t, (Finset.mem_filter.mp ht).2, hbox⟩

theorem section4_sum_inv_sq_lt_two (L : ℕ) :
    ∑ j ∈ Finset.range L, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 < 2 := by
  induction L with
  | zero => simp
  | succ L _ =>
    suffices hsharp : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / ((n + 1 : ℕ) : ℝ) by
      have hpos : (0 : ℝ) < 1 / ((L + 1 : ℕ) : ℝ) := by positivity
      linarith [hsharp L]
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have hdiff : 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) =
            1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by field_simp; push_cast; ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
        nlinarith
      linarith

theorem section4_total_covered_lt_D_div_32 {D : ℝ} (hD : 0 < D) (L : ℕ) :
    ∑ j ∈ Finset.range L, D / (64 * ((j + 1 : ℕ) : ℝ) ^ 2) < D / 32 := by
  have hsum := section4_sum_inv_sq_lt_two L
  have hrewrite : ∑ j ∈ Finset.range L, D / (64 * ((j + 1 : ℕ) : ℝ) ^ 2) =
      (D / 64) * ∑ j ∈ Finset.range L, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrewrite]; nlinarith

/-! ### Section 4: Large Induced Matchings via Strip Construction (Section 7) -/

lemma card_agreement_ge_le {r : ℕ} (w₀ : Fin r → Fin 16) (k : ℕ) :
    (Finset.univ.filter (fun w : Fin r → Fin 16 =>
      k ≤ (Finset.univ.filter (fun i : Fin r => w i = w₀ i)).card)).card ≤
      2 ^ r * 16 ^ (r - k) := by
  classical
  let Bad := Finset.univ.filter (fun w : Fin r → Fin 16 =>
    k ≤ (Finset.univ.filter (fun i : Fin r => w i = w₀ i)).card)
  let Ksub := (Finset.univ : Finset (Fin r)).powersetCard k
  let Piece (T : Finset (Fin r)) := Finset.univ.filter (fun w : Fin r → Fin 16 => ∀ i ∈ T, w i = w₀ i)
  have hsub : Bad ⊆ Ksub.biUnion Piece := by
    intro w hw
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hw).2
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun i hi => (Finset.mem_filter.mp (hTsub hi)).2⟩
  have hpiece_card : ∀ T ∈ Ksub, (Piece T).card = 16 ^ (r - k) := by
    intro T hT
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have hpi : Piece T = Fintype.piFinset (fun i : Fin r => if i ∈ T then ({w₀ i} : Finset (Fin 16)) else Finset.univ) := by
      ext w; simp only [Piece, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i; split_ifs with hi <;> [exact Finset.mem_singleton.mpr (h i hi); exact Finset.mem_univ _]
      · intro h i hi; specialize h i; simp only [hi, ↓reduceIte, Finset.mem_singleton] at h; exact h
    rw [hpi, Fintype.card_piFinset]
    have hsplit : ∏ i : Fin r, (if i ∈ T then ({w₀ i} : Finset (Fin 16)) else Finset.univ).card =
        (∏ i ∈ T, (if i ∈ T then ({w₀ i} : Finset (Fin 16)) else Finset.univ).card) *
        (∏ i ∈ Finset.univ \ T, (if i ∈ T then ({w₀ i} : Finset (Fin 16)) else Finset.univ).card) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff]
      congr 1; exact (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
    rw [hsplit]
    have h1 : ∏ i ∈ T, (if i ∈ T then ({w₀ i} : Finset (Fin 16)) else Finset.univ).card = 1 := by
      calc ∏ i ∈ T, _ = ∏ _i ∈ T, 1 := Finset.prod_congr rfl fun i hi => by simp [hi]
        _ = 1 := Finset.prod_const_one
    have h2 : ∏ i ∈ Finset.univ \ T, (if i ∈ T then ({w₀ i} : Finset (Fin 16)) else Finset.univ).card = 16 ^ (r - k) := by
      calc ∏ i ∈ Finset.univ \ T, _ = ∏ _i ∈ Finset.univ \ T, 16 := Finset.prod_congr rfl fun i hi => by
              have hnot : i ∉ T := (Finset.mem_sdiff.mp hi).2; simp [hnot]
        _ = 16 ^ (r - k) := by
              rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
    rw [h1, h2, one_mul]
  calc Bad.card ≤ (Ksub.biUnion Piece).card := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ Ksub, (Piece T).card := Finset.card_biUnion_le
    _ = Ksub.card * 16 ^ (r - k) := by rw [Finset.sum_congr rfl hpiece_card, Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ r * 16 ^ (r - k) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_le_two_pow r k

theorem exists_code_words_16 (r : ℕ) :
    ∃ C : Finset (Fin r → Fin 16),
      C.card = 2 ^ r ∧
      ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ →
        (Finset.univ.filter (fun i : Fin r => w₁ i = w₂ i)).card ≤ r / 2 := by
  classical
  suffices h : ∀ n : ℕ, n ≤ 2 ^ r →
      ∃ C : Finset (Fin r → Fin 16),
        C.card = n ∧
        ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ →
          (Finset.univ.filter (fun i : Fin r => w₁ i = w₂ i)).card ≤ r / 2 from h (2 ^ r) (le_refl _)
  intro n hn
  induction n with
  | zero => exact ⟨∅, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ n ih =>
    obtain ⟨C, hCcard, hCagree⟩ := ih (Nat.le_of_succ_le hn)
    let k := r / 2 + 1
    let Ball (w₀ : Fin r → Fin 16) :=
      Finset.univ.filter (fun w : Fin r → Fin 16 =>
        k ≤ (Finset.univ.filter (fun i : Fin r => w i = w₀ i)).card)
    let Forb := C ∪ C.biUnion Ball
    have hForb_lt : Forb.card < (Finset.univ : Finset (Fin r → Fin 16)).card := by
      have huniv : (Finset.univ : Finset (Fin r → Fin 16)).card = 16 ^ r := by simp [Fintype.card_fin]
      rw [huniv]
      by_cases hr0 : r = 0
      · subst hr0; have hn0 : n = 0 := by omega
        subst hn0; simp [Forb, Finset.card_eq_zero.mp hCcard]
      · have hC_sub_ball : C ⊆ C.biUnion Ball := fun w₀ hw₀ =>
          Finset.mem_biUnion.mpr ⟨w₀, hw₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, by simp; omega⟩⟩
        rw [show Forb = C.biUnion Ball from Finset.union_eq_right.mpr hC_sub_ball]
        have hball_le : (C.biUnion Ball).card ≤ n * (2 ^ r * 16 ^ (r - k)) := by
          calc (C.biUnion Ball).card ≤ ∑ w₀ ∈ C, (Ball w₀).card := Finset.card_biUnion_le
            _ ≤ ∑ _w₀ ∈ C, (2 ^ r * 16 ^ (r - k)) := Finset.sum_le_sum fun w₀ _ => card_agreement_ge_le w₀ k
            _ = n * (2 ^ r * 16 ^ (r - k)) := by rw [Finset.sum_const, smul_eq_mul, hCcard]
        have hlt1 : n * (2 ^ r * 16 ^ (r - k)) < 2 ^ r * (2 ^ r * 16 ^ (r - k)) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        have hle2 : 2 ^ r * (2 ^ r * 16 ^ (r - k)) ≤ 16 ^ r := by
          have h16 : (16 : ℕ) = 2 ^ 4 := by decide
          rw [h16, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        exact lt_of_le_of_lt hball_le (lt_of_lt_of_le hlt1 hle2)
    have hnonempty : (Finset.univ \ Forb).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨w, hw⟩ := hnonempty
    have hw_notForb : w ∉ Forb := (Finset.mem_sdiff.mp hw).2
    have hw_notC : w ∉ C := fun hmem => hw_notForb (Finset.mem_union_left _ hmem)
    refine ⟨insert w C, by rw [Finset.card_insert_of_notMem hw_notC, hCcard], ?_⟩
    intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_insert.mp hw₁ with rfl | hw₁C <;>
    rcases Finset.mem_insert.mp hw₂ with rfl | hw₂C
    · exact (hne rfl).elim
    · by_contra hgt; push Not at hgt
      exact hw_notForb (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w₂, hw₂C, Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, by omega⟩⟩))
    · by_contra hgt; push Not at hgt
      have hsym : Finset.univ.filter (fun i : Fin r => w₂ i = w₁ i) =
          Finset.univ.filter (fun i : Fin r => w₁ i = w₂ i) := by ext i; simp [eq_comm]
      exact hw_notForb (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w₁, hw₁C, Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, by rw [hsym]; omega⟩⟩))
    · exact hCagree w₁ hw₁C w₂ hw₂C hne

def stripValid (r P : ℕ) (w : Fin r → Fin 16) (x : (Fin r × Fin 16) → Fin P) : Prop :=
  (∀ i : Fin r, (x (i, w i)).val + 1 < P) ∧
  (∑ i : Fin r, (x (i, w i)).val) % (2 * r) < r / 2

def stripStep (r P : ℕ) (w : Fin r → Fin 16) (x : (Fin r × Fin 16) → Fin P) :
    (Fin r × Fin 16) → Fin P := fun p =>
  if p.2 = w p.1 then
    if hlt : (x p).val + 1 < P then ⟨(x p).val + 1, hlt⟩ else x p
  else x p

def stripEdge (r P : ℕ) (w : Fin r → Fin 16) (x y : (Fin r × Fin 16) → Fin P) : Prop :=
  stripValid r P w x ∧ y = stripStep r P w x

lemma stripStep_sum_eq {r P : ℕ} {w w' : Fin r → Fin 16} {x : (Fin r × Fin 16) → Fin P}
    (hx : stripValid r P w' x) :
    ∑ i : Fin r, (stripStep r P w' x (i, w i)).val =
      (∑ i : Fin r, (x (i, w i)).val) + (Finset.univ.filter (fun i : Fin r => w i = w' i)).card := by
  classical
  have hterm : ∀ i : Fin r,
      (stripStep r P w' x (i, w i)).val =
        (x (i, w i)).val + if w i = w' i then 1 else 0 := by
    intro i; dsimp only [stripStep]
    by_cases heq : w i = w' i
    · simp [heq, hx.1 i]
    · simp [heq]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

theorem stripMatching_isInduced {r P : ℕ} (hr_even : Even r) (hr2 : 2 ≤ r)
    {w w' : Fin r → Fin 16}
    (hagree : (Finset.univ.filter (fun i : Fin r => w i = w' i)).card ≤ r / 2)
    {x x' y : (Fin r × Fin 16) → Fin P}
    (hx : stripValid r P w x) (hy : stripEdge r P w x' y) (hcross : stripEdge r P w' x y) :
    False := by
  obtain ⟨k, rfl⟩ := hr_even
  have hsum_y_w : ∑ i : Fin (k + k), (y (i, w i)).val =
      (∑ i : Fin (k + k), (x' (i, w i)).val) + (k + k) := by
    rw [hy.2, stripStep_sum_eq hy.1]; simp
  have hsum_y_w' : ∑ i : Fin (k + k), (y (i, w i)).val =
      (∑ i : Fin (k + k), (x (i, w i)).val) +
        (Finset.univ.filter (fun i : Fin (k + k) => w i = w' i)).card := by
    rw [hcross.2, stripStep_sum_eq hcross.1]
  have hx_mod : (∑ i : Fin (k + k), (x (i, w i)).val) % (2 * (k + k)) < k := by have := hx.2; omega
  have hx'_mod : (∑ i : Fin (k + k), (x' (i, w i)).val) % (2 * (k + k)) < k := by have := hy.1.2; omega
  have hagree_k : (Finset.univ.filter (fun i : Fin (k + k) => w i = w' i)).card ≤ k := by omega
  have hmod1 : (∑ i : Fin (k + k), (y (i, w i)).val) % (2 * (k + k)) =
      (∑ i : Fin (k + k), (x' (i, w i)).val) % (2 * (k + k)) + (k + k) := by
    rw [hsum_y_w, Nat.add_mod, Nat.mod_eq_of_lt (by omega : k + k < 2 * (k + k)),
        Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (∑ i : Fin (k + k), (y (i, w i)).val) % (2 * (k + k)) =
      (∑ i : Fin (k + k), (x (i, w i)).val) % (2 * (k + k)) +
        (Finset.univ.filter (fun i : Fin (k + k) => w i = w' i)).card := by
    rw [hsum_y_w', Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : (Finset.univ.filter (fun i : Fin (k + k) => w i = w' i)).card < 2 * (k + k)),
        Nat.mod_eq_of_lt (by omega)]
  omega

lemma stripEdge_left_unique {r P : ℕ} {w : Fin r → Fin 16} {x₁ x₂ y : (Fin r × Fin 16) → Fin P}
    (h1 : stripEdge r P w x₁ y) (h2 : stripEdge r P w x₂ y) : x₁ = x₂ := by
  funext p
  have hy : stripStep r P w x₁ p = stripStep r P w x₂ p := congrFun (h1.2.symm.trans h2.2) p
  dsimp only [stripStep] at hy
  by_cases hp : p.2 = w p.1
  · have hlt1 : (x₁ p).val + 1 < P := by rcases p with ⟨i, j⟩; dsimp only at hp; subst hp; exact h1.1.1 i
    have hlt2 : (x₂ p).val + 1 < P := by rcases p with ⟨i, j⟩; dsimp only at hp; subst hp; exact h2.1.1 i
    simp only [hp, ↓reduceIte, ↓reduceDIte, hlt1, hlt2] at hy
    exact Fin.ext (by have := congrArg Fin.val hy; dsimp at this; omega)
  · simp only [hp, ↓reduceIte] at hy; exact hy

open Classical in
/-- Exact count of valid strip-matching endpoints for a word `w` with `P = 4 * r^2`, `r` even, `2 ≤ r`:
at least `P^(16*r) / 8` grid points satisfy `stripValid r P w x`. -/
lemma card_stripValid_ge {r : ℕ} (hr_even : Even r) (hr2 : 2 ≤ r) (w : Fin r → Fin 16) :
    (4 * r ^ 2) ^ (16 * r) / 8 ≤
      (Finset.univ.filter (fun x : (Fin r × Fin 16) → Fin (4 * r ^ 2) =>
        stripValid r (4 * r ^ 2) w x)).card := by
  classical
  set P := 4 * r ^ 2
  have hP_pos : 0 < P := by positivity
  let Grid := (Fin r × Fin 16) → Fin P
  let ResSet : Finset Grid :=
    Finset.univ.filter (fun x : Grid => (∑ i : Fin r, (x (i, w i)).val) % (2 * r) < r / 2)
  let BndSet : Finset Grid :=
    Finset.univ.filter (fun x : Grid => ∃ i : Fin r, ¬ ((x (i, w i)).val + 1 < P))
  let ValidSet : Finset Grid := Finset.univ.filter (fun x : Grid => stripValid r P w x)
  -- 1. `ResSet \ BndSet ⊆ ValidSet`, so `ResSet.card ≤ ValidSet.card + BndSet.card`.
  have hsub : ResSet ⊆ ValidSet ∪ BndSet := by
    intro x hx
    by_cases hb : ∀ i : Fin r, (x (i, w i)).val + 1 < P
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hb, (Finset.mem_filter.mp hx).2⟩)
    · have hb' : ∃ i : Fin r, ¬ ((x (i, w i)).val + 1 < P) := by simpa only [not_forall] using hb
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hb'⟩)
  have hcard_sub : ResSet.card ≤ ValidSet.card + BndSet.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- 2. Exact count of `ResSet`: fix all coords except `p₀ = (0, w 0)`; as `x p₀` varies in `Fin P`,
  --    since `P = (2*r)*(2*r)`, exactly `(r/2)*(2*r) = r^2` values give residue `< r/2`.
  let p₀ : Fin r × Fin 16 := (⟨0, by omega⟩, w ⟨0, by omega⟩)
  let RestType := {p : Fin r × Fin 16 // p ≠ p₀} → Fin P
  let splitEquiv : Grid ≃ (Fin P × RestType) :=
    { toFun := fun x => (x p₀, fun q => x q.1)
      invFun := fun y p => if h : p = p₀ then y.1 else y.2 ⟨p, h⟩
      left_inv := fun x => by
        funext p; dsimp only; split_ifs with h
        · exact h ▸ rfl
        · rfl
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (by simp) (by funext ⟨p, hp⟩; simp [hp]) }
  have hRes_card : ResSet.card = r ^ 2 * P ^ (16 * r - 1) := by
    -- Biject `ResSet` with `{y : Fin P × RestType | (y.1.val + restSum y.2) % (2*r) < r/2}`.
    let restSum' (b : RestType) : ℕ :=
      ∑ i : Fin r, if h : (i, w i) = p₀ then 0 else (b ⟨(i, w i), h⟩).val
    have hsum_eq : ∀ x : Grid,
        ∑ i : Fin r, (x (i, w i)).val = (splitEquiv x).1.val + restSum' (splitEquiv x).2 := by
      intro x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r))]
      congr 1
      dsimp only [restSum', splitEquiv]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r))]
      simp only [p₀, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : (i, w i) ≠ (⟨0, by omega⟩, w ⟨0, by omega⟩) := fun h =>
        (Finset.mem_erase.mp hi).1 (congrArg Prod.fst h)
      simp [hne]
    have hbij : ResSet.card =
        (Finset.univ.filter (fun y : Fin P × RestType =>
          (y.1.val + restSum' y.2) % (2 * r) < r / 2)).card := by
      refine Finset.card_bij (fun x _ => splitEquiv x) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hsum_eq x]; exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact splitEquiv.injective h
      · intro y hy
        refine ⟨splitEquiv.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, splitEquiv.apply_symm_apply y⟩
        rw [hsum_eq, splitEquiv.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2
    rw [hbij]
    -- Count fiberwise over `b : RestType`.
    have hfib : ∀ b : RestType,
        (Finset.univ.filter (fun a : Fin P => (a.val + restSum' b) % (2 * r) < r / 2)).card = r ^ 2 := by
      intro b
      set s := restSum' b
      -- Partition `Fin P = Fin ((2*r)*(2*r))` into `2*r` blocks of length `2*r`.
      have hblock : ∀ q : Fin (2 * r),
          (Finset.univ.filter (fun t : Fin (2 * r) => (q.val * (2 * r) + t.val + s) % (2 * r) < r / 2)).card = r / 2 := by
        intro q
        -- Biject `Fin (2*r)` with itself via `t ↦ (t + s) % (2*r)`.
        let rot : Fin (2 * r) ≃ Fin (2 * r) :=
          { toFun := fun t => ⟨(t.val + s) % (2 * r), Nat.mod_lt _ (by omega)⟩
            invFun := fun u => ⟨(u.val + (2 * r - s % (2 * r))) % (2 * r), Nat.mod_lt _ (by omega)⟩
            left_inv := fun t => by
              ext; dsimp only
              have hlt : t.val < 2 * r := t.isLt
              have hms : s % (2 * r) < 2 * r := Nat.mod_lt s (by omega)
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have heq : t.val + s + (2 * r - s % (2 * r)) = t.val + (s / (2 * r) + 1) * (2 * r) := by
                have := Nat.div_add_mod s (2 * r)
                have hmul : (s / (2 * r) + 1) * (2 * r) = 2 * r * (s / (2 * r)) + 2 * r := by ring
                omega
              rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
            right_inv := fun u => by
              ext; dsimp only
              have hlt : u.val < 2 * r := u.isLt
              have hms : s % (2 * r) < 2 * r := Nat.mod_lt s (by omega)
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have heq : u.val + (2 * r - s % (2 * r)) + s = u.val + (s / (2 * r) + 1) * (2 * r) := by
                have := Nat.div_add_mod s (2 * r)
                have hmul : (s / (2 * r) + 1) * (2 * r) = 2 * r * (s / (2 * r)) + 2 * r := by ring
                omega
              rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt] }
        have hbij2 : (Finset.univ.filter (fun t : Fin (2 * r) =>
            (q.val * (2 * r) + t.val + s) % (2 * r) < r / 2)).card =
            (Finset.univ.filter (fun u : Fin (2 * r) => u.val < r / 2)).card := by
          refine Finset.card_bij (fun t _ => rot t) ?_ ?_ ?_
          · intro t ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have h1 := (Finset.mem_filter.mp ht).2
            have heq : (q.val * (2 * r) + t.val + s) % (2 * r) = (t.val + s) % (2 * r) := by
              rw [add_assoc, Nat.mul_add_mod_self_right]
            simpa [rot, heq] using h1
          · intro t₁ _ t₂ _ h; exact rot.injective h
          · intro u hu
            refine ⟨rot.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rot.apply_symm_apply u⟩
            have h1 := (Finset.mem_filter.mp hu).2
            have heq : (q.val * (2 * r) + (rot.symm u).val + s) % (2 * r) = ((rot.symm u).val + s) % (2 * r) := by
              rw [add_assoc, Nat.mul_add_mod_self_right]
            rw [heq]; change (rot (rot.symm u)).val < r / 2; rw [rot.apply_symm_apply]; exact h1
        rw [hbij2]
        have hlt_card : (Finset.univ.filter (fun u : Fin (2 * r) => u.val < r / 2)).card = r / 2 := by
          conv_rhs => rw [← Fintype.card_fin (r / 2), ← Finset.card_univ]
          refine Finset.card_bij (fun (u : Fin (2 * r)) hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin (r / 2))) ?_ ?_ ?_
          · intro u _; exact Finset.mem_univ _
          · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (r / 2) → ℕ) h)
          · intro v _
            exact ⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩, rfl⟩
        exact hlt_card
      let decomp : Fin P ≃ Fin (2 * r) × Fin (2 * r) :=
        { toFun := fun a => (⟨a.val / (2 * r), Nat.div_lt_of_lt_mul (by have := a.isLt; dsimp [P] at this; nlinarith)⟩,
                             ⟨a.val % (2 * r), Nat.mod_lt _ (by omega)⟩)
          invFun := fun qt => ⟨qt.1.val * (2 * r) + qt.2.val, by
            have h1 := qt.1.isLt; have h2 := qt.2.isLt; dsimp [P]; nlinarith⟩
          left_inv := fun a => by ext; dsimp; rw [mul_comm]; exact Nat.div_add_mod a.val (2 * r)
          right_inv := fun ⟨q, t⟩ => by
            refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
            · dsimp; rw [mul_comm q.val (2 * r), Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.isLt, add_zero]
            · dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.isLt] }
      have hcard_prod : (Finset.univ.filter (fun a : Fin P => (a.val + s) % (2 * r) < r / 2)).card =
          ∑ q : Fin (2 * r), (Finset.univ.filter (fun t : Fin (2 * r) =>
            (q.val * (2 * r) + t.val + s) % (2 * r) < r / 2)).card := by
        have h1 : (Finset.univ.filter (fun a : Fin P => (a.val + s) % (2 * r) < r / 2)).card =
            (Finset.univ.filter (fun qt : Fin (2 * r) × Fin (2 * r) =>
              (qt.1.val * (2 * r) + qt.2.val + s) % (2 * r) < r / 2)).card := by
          refine Finset.card_bij (fun a _ => decomp a) ?_ ?_ ?_
          · intro a ha
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hda : (decomp a).1.val * (2 * r) + (decomp a).2.val = a.val := by
              dsimp [decomp]; rw [mul_comm]; exact Nat.div_add_mod a.val (2 * r)
            rw [hda]; exact (Finset.mem_filter.mp ha).2
          · intro a₁ _ a₂ _ h; exact decomp.injective h
          · intro qt hqt
            refine ⟨decomp.symm qt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, decomp.apply_symm_apply qt⟩
            exact (Finset.mem_filter.mp hqt).2
        rw [h1, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
      rw [hcard_prod]
      simp_rw [hblock, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      obtain ⟨k, rfl⟩ := hr_even
      have : (k + k) / 2 = k := by omega
      rw [this]; ring
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    have hinner : ∀ b : RestType,
        (∑ a : Fin P, if (a.val + restSum' b) % (2 * r) < r / 2 then 1 else 0) = r ^ 2 := by
      intro b; rw [← Finset.card_filter]; exact hfib b
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hRest_card : Fintype.card RestType = P ^ (16 * r - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_unique]
      ring_nf
    rw [hRest_card, mul_comm]
  -- 3. Upper bound `BndSet.card ≤ r * P^(16 * r - 1)`.
  have hBnd_card : BndSet.card ≤ r * P ^ (16 * r - 1) := by
    let BadI (i : Fin r) : Finset Grid :=
      Finset.univ.filter (fun x : Grid => ¬ ((x (i, w i)).val + 1 < P))
    have hsubB : BndSet ⊆ Finset.univ.biUnion BadI := by
      intro x hx
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi⟩⟩
    have hBadI_card : ∀ i : Fin r, (BadI i).card = P ^ (16 * r - 1) := by
      intro i
      let pi : Fin r × Fin 16 := (i, w i)
      let RestI := {p : Fin r × Fin 16 // p ≠ pi} → Fin P
      have hbij : (BadI i).card = Fintype.card RestI := by
        refine Finset.card_bij (fun x _ q => x q.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          funext p
          by_cases hp : p = pi
          · subst hp
            have h1 : ¬ ((x₁ pi).val + 1 < P) := (Finset.mem_filter.mp hx₁).2
            have h2 : ¬ ((x₂ pi).val + 1 < P) := (Finset.mem_filter.mp hx₂).2
            exact Fin.ext (by have := (x₁ pi).isLt; have := (x₂ pi).isLt; omega)
          · exact congrFun heq ⟨p, hp⟩
        · intro b _
          refine ⟨fun p => if h : p = pi then ⟨P - 1, by omega⟩ else b ⟨p, h⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pi]; omega⟩, ?_⟩
          funext ⟨p, hp⟩; simp [hp]
      rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_unique]
      congr 1; ring_nf
    calc BndSet.card ≤ (Finset.univ.biUnion BadI).card := Finset.card_le_card hsubB
      _ ≤ ∑ i : Fin r, (BadI i).card := Finset.card_biUnion_le
      _ = r * P ^ (16 * r - 1) := by
          simp_rw [hBadI_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- 4. Combine: `r^2 * P^(16r - 1) - r * P^(16r - 1) ≥ (P/8) * P^(16r - 1) = P^(16r) / 8`.
  have hP_pow : P ^ (16 * r) = P * P ^ (16 * r - 1) := by
    conv_lhs => rw [show 16 * r = (16 * r - 1) + 1 by omega, pow_succ, mul_comm]
  have hgap : P * P ^ (16 * r - 1) ≤ 8 * (r ^ 2 - r) * P ^ (16 * r - 1) := by
    refine Nat.mul_le_mul_right _ ?_
    dsimp [P]
    have : 4 * r ^ 2 ≤ 8 * (r ^ 2 - r) := by
      have hr2_ge : 2 * r ≤ r ^ 2 := by nlinarith
      omega
    exact this
  have h1 : (r ^ 2 - r) * P ^ (16 * r - 1) ≤ ValidSet.card := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_of_le_add (by linarith [hcard_sub, hRes_card, hBnd_card])
  rw [hP_pow]
  have h2 : P * P ^ (16 * r - 1) ≤ 8 * ValidSet.card := by
    calc P * P ^ (16 * r - 1) ≤ 8 * (r ^ 2 - r) * P ^ (16 * r - 1) := hgap
      _ = 8 * ((r ^ 2 - r) * P ^ (16 * r - 1)) := by ring
      _ ≤ 8 * ValidSet.card := Nat.mul_le_mul_left 8 h1
  change P * P ^ (16 * r - 1) / 8 ≤ ValidSet.card
  omega

/-- Complete Section 7 Induced Matching Theorem:
For any even `r ≥ 2`, letting `M = 2^r`, `P = 4 * r^2`, `T = 2 ^ Nat.clog 2 (P ^ (16 * r))`,
and `D = T / 16`, there exist `posGrp, negGrp : Fin M → Fin D → Fin T` such that:
1. `posGrp m` and `negGrp m` are injective for every mode `m`,
2. the `M` matchings are edge-disjoint and induced: if an edge of mode `m₂` joins a left endpoint
   of mode `m₁` to a right endpoint of mode `m₁`, then `m₁ = m₂` and it is the same cell. -/
theorem stripMatching_exists (r : ℕ) (hr_even : Even r) (hr2 : 2 ≤ r) :
    let M := 2 ^ r
    let P := 4 * r ^ 2
    let T := 2 ^ (Nat.clog 2 (P ^ (16 * r)))
    let D := T / 16
    ∃ (posGrp negGrp : Fin M → Fin D → Fin T),
      (∀ m, Function.Injective (posGrp m)) ∧
      (∀ m, Function.Injective (negGrp m)) ∧
      (∀ m₁ m₂ c₁ c₂ c₃,
        posGrp m₁ c₁ = posGrp m₂ c₂ → negGrp m₁ c₃ = negGrp m₂ c₂ →
        m₁ = m₂ ∧ c₁ = c₂ ∧ c₃ = c₂) := by
  classical
  dsimp only
  set M := 2 ^ r
  set P := 4 * r ^ 2
  set T := 2 ^ (Nat.clog 2 (P ^ (16 * r)))
  set D := T / 16
  obtain ⟨Words, hWcard, hWagree⟩ := exists_code_words_16 r
  let wordEquiv : Fin M ≃ {w // w ∈ Words} :=
    Fintype.equivOfCardEq (by simp [M, hWcard])
  let W (m : Fin M) : Fin r → Fin 16 := (wordEquiv m).1
  have hW_inj : Function.Injective W := fun m₁ m₂ h =>
    wordEquiv.injective (Subtype.ext h)
  -- Embed `Grid = (Fin r × Fin 16) → Fin P` into `Fin T` since `P^(16*r) ≤ T`.
  let Grid := (Fin r × Fin 16) → Fin P
  have hGrid_card : Fintype.card Grid = P ^ (16 * r) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        mul_comm r 16]
  have hGrid_le_T : Fintype.card Grid ≤ T := by
    rw [hGrid_card]; exact Nat.le_pow_clog (by omega) _
  let gridEmb : Grid ↪ Fin T :=
    (Fintype.equivFin Grid).toEmbedding.trans (Fin.castLEEmb hGrid_le_T)
  -- Check `D ≤ (ValidSet (W m)).card` because `T < 2 * P^(16*r)` so `D = T / 16 ≤ P^(16*r) / 8`.
  have hP_pos : 1 ≤ P ^ (16 * r) := Nat.one_le_pow _ _ (by positivity)
  have hT_lt : T < 2 * P ^ (16 * r) := by
    have hgt1 : 1 < P ^ (16 * r) := by
      have hP2 : 2 ≤ P := by dsimp [P]; nlinarith
      have h2pow : 2 ^ 1 ≤ 2 ^ (16 * r) := Nat.pow_le_pow_right (by omega) (by omega)
      have hPpow : 2 ^ (16 * r) ≤ P ^ (16 * r) := Nat.pow_le_pow_left hP2 (16 * r)
      omega
    have hclog_pos : 1 ≤ Nat.clog 2 (P ^ (16 * r)) := Nat.clog_pos (by omega) hgt1
    have hpred : 2 ^ (Nat.clog 2 (P ^ (16 * r)) - 1) < P ^ (16 * r) :=
      Nat.pow_pred_clog_lt_self 2 hgt1
    have hT_eq : T = 2 * 2 ^ (Nat.clog 2 (P ^ (16 * r)) - 1) := by
      dsimp [T]; conv_lhs => rw [show Nat.clog 2 (P ^ (16 * r)) = (Nat.clog 2 (P ^ (16 * r)) - 1) + 1 by omega,
        pow_succ, mul_comm]
    omega
  have hD_le : ∀ m : Fin M, D ≤ (Finset.univ.filter (fun x : Grid => stripValid r P (W m) x)).card := by
    intro m
    have hge := card_stripValid_ge hr_even hr2 (W m)
    have : D ≤ P ^ (16 * r) / 8 := by dsimp [D]; omega
    exact le_trans this hge
  -- For each `m`, choose an injection `pick m : Fin D ↪ {x : Grid // stripValid r P (W m) x}`.
  let pick (m : Fin M) : Fin D ↪ Grid :=
    (Fin.castLEEmb (hD_le m)).trans
      ((Fintype.equivFinOfCardEq (Fintype.card_subtype (fun x : Grid => stripValid r P (W m) x))).symm.toEmbedding.trans
        (Function.Embedding.subtype _))
  have hpick_valid : ∀ m c, stripValid r P (W m) (pick m c) := fun m c =>
    ((Fintype.equivFinOfCardEq (Fintype.card_subtype (fun x : Grid => stripValid r P (W m) x))).symm
      (Fin.castLE (hD_le m) c)).2
  let posGrp (m : Fin M) (c : Fin D) : Fin T := gridEmb (pick m c)
  let negGrp (m : Fin M) (c : Fin D) : Fin T := gridEmb (stripStep r P (W m) (pick m c))
  refine ⟨posGrp, negGrp, ?_, ?_, ?_⟩
  · intro m c₁ c₂ h
    exact (pick m).injective (gridEmb.injective h)
  · intro m c₁ c₂ h
    have hstep := gridEmb.injective h
    exact (pick m).injective (stripEdge_left_unique ⟨hpick_valid m c₁, rfl⟩ ⟨hpick_valid m c₂, hstep⟩)
  · intro m₁ m₂ c₁ c₂ c₃ hpos hneg
    have hx : pick m₁ c₁ = pick m₂ c₂ := gridEmb.injective hpos
    have hy : stripStep r P (W m₁) (pick m₁ c₃) = stripStep r P (W m₂) (pick m₂ c₂) := gridEmb.injective hneg
    by_cases hm : m₁ = m₂
    · subst hm
      have hc12 : c₁ = c₂ := (pick m₁).injective hx
      have hc32 : c₃ = c₂ := (pick m₁).injective
        (stripEdge_left_unique ⟨hpick_valid m₁ c₃, rfl⟩ ⟨hpick_valid m₁ c₂, hy⟩)
      exact ⟨rfl, hc12, hc32⟩
    · have hneW : W m₁ ≠ W m₂ := fun h => hm (hW_inj h)
      have hagree := hWagree (W m₁) (wordEquiv m₁).2 (W m₂) (wordEquiv m₂).2 hneW
      exfalso
      exact stripMatching_isInduced hr_even hr2 hagree
        (hpick_valid m₁ c₁)
        ⟨hpick_valid m₁ c₃, rfl⟩
        ⟨hx ▸ hpick_valid m₂ c₂, hy.trans (by rw [hx])⟩

/-! ### Section 5: Pairs of Masks over `GaloisField 2 D` (Sections 12–13) -/

def maskAlgCompat {K : Type*} [Field K] (L R : K × K × K) : Prop :=
  R.2.1 = L.2.1 + L.1 + R.1 ∧ R.2.2 = L.2.2 + R.2.1 * L.2.1

theorem mask_no_four_cycle {K : Type*} [Field K] [CharP K 2]
    {L₁ L₂ R₁ R₂ : K × K × K}
    (hLne : L₁ ≠ L₂)
    (h11 : maskAlgCompat L₁ R₁) (h21 : maskAlgCompat L₂ R₁)
    (h12 : maskAlgCompat L₁ R₂) (h22 : maskAlgCompat L₂ R₂) :
    R₁ = R₂ := by
  rcases L₁ with ⟨u₁, x₁, y₁⟩; rcases L₂ with ⟨u₂, x₂, y₂⟩
  rcases R₁ with ⟨v₁, a₁, b₁⟩; rcases R₂ with ⟨v₂, a₂, b₂⟩
  rcases h11 with ⟨ha11, hb11⟩; rcases h21 with ⟨ha21, hb21⟩
  rcases h12 with ⟨ha12, hb12⟩; rcases h22 with ⟨ha22, hb22⟩
  dsimp only at ha11 hb11 ha21 hb21 ha12 hb12 ha22 hb22
  have hxne : x₁ ≠ x₂ := by
    intro hx; subst hx
    have hy : y₁ = y₂ := add_right_cancel (hb11.symm.trans hb21)
    have hu : u₁ = u₂ := add_left_cancel (add_right_cancel (ha11.symm.trans ha21))
    exact hLne (Prod.ext hu (Prod.ext rfl hy))
  have hdiff_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxne
  have ha1_eq : a₁ * (x₁ - x₂) = y₂ - y₁ := by linear_combination hb11.symm.trans hb21
  have ha2_eq : a₂ * (x₁ - x₂) = y₂ - y₁ := by linear_combination hb12.symm.trans hb22
  have ha_eq : a₁ = a₂ := mul_right_cancel₀ hdiff_ne (ha1_eq.trans ha2_eq.symm)
  subst ha_eq
  exact Prod.ext (add_left_cancel (ha11.symm.trans ha12)) (Prod.ext rfl (hb11.trans hb12.symm))

def maskCoverEquiv {K : Type*} [Field K] [CharP K 2] (F : K) :
    (K × K × K) ≃ (K × K × K) where
  toFun L := (L.1 + F, L.2.1 + F, L.2.2 + (L.2.1 + F) * L.2.1)
  invFun R := (R.1 + F, R.2.1 + F, R.2.2 + R.2.1 * (R.2.1 + F))
  left_inv L := by
    rcases L with ⟨u, x, y⟩
    have h2 : ∀ z : K, z + F + F = z := fun z => by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    refine Prod.ext (h2 u) (Prod.ext (h2 x) ?_)
    dsimp only; rw [h2 x, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  right_inv R := by
    rcases R with ⟨v, a, b⟩
    have h2 : ∀ z : K, z + F + F = z := fun z => by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    refine Prod.ext (h2 v) (Prod.ext (h2 a) ?_)
    dsimp only; rw [h2 a, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma maskCoverEquiv_compat {K : Type*} [Field K] [CharP K 2] (F : K) (L : K × K × K) :
    maskAlgCompat L (maskCoverEquiv F L) := by
  rcases L with ⟨u, x, y⟩
  refine ⟨?_, rfl⟩
  dsimp only [maskCoverEquiv]
  have h : x + u + (u + F) = x + F := by
    rw [add_assoc, ← add_assoc u u F, CharTwo.add_self_eq_zero, zero_add]
  exact h.symm

inductive MaskSelector (K : Type*) where
  | left (idx : K × K × K) (copy : ℕ)
  | right (idx : K × K × K) (copy : ℕ)
  deriving DecidableEq

def MaskSelector.mask {K : Type*} {D : ℕ} (supp : K → Finset (Fin D)) :
    MaskSelector K → Finset (Fin D)
  | .left idx _ => supp idx.1
  | .right idx _ => supp idx.1

def maskSelectorCompat {K : Type*} [Field K] {D : ℕ} (supp : K → Finset (Fin D)) (bound : ℕ)
    (s₁ s₂ : MaskSelector K) : Prop :=
  s₁ = s₂ ∨
  match s₁, s₂ with
  | .left L _, .right R _ => maskAlgCompat L R ∧ (supp L.1 ∪ supp R.1).card ≤ bound
  | .right R _, .left L _ => maskAlgCompat L R ∧ (supp L.1 ∪ supp R.1).card ≤ bound
  | _, _ => False

theorem mask_size_criterion {K : Type*} [Field K] [CharP K 2] [DecidableEq K] {D bound : ℕ}
    (supp : K → Finset (Fin D))
    (Spos Sneg : Finset (MaskSelector K))
    (hpos_ne : Spos.Nonempty) (hneg_ne : Sneg.Nonempty)
    (hvalid_pos : ∀ s ∈ Spos, (s.mask supp).card ≤ bound)
    (hvalid_neg : ∀ s ∈ Sneg, (s.mask supp).card ≤ bound)
    (hcompat : ∀ s₁ ∈ Spos, ∀ s₂ ∈ Sneg, maskSelectorCompat supp bound s₁ s₂) :
    ((Spos.biUnion (MaskSelector.mask supp)) ∩ (Sneg.biUnion (MaskSelector.mask supp))).card ≤
      bound := by
  classical
  let Bpos := Spos.biUnion (MaskSelector.mask supp)
  let Bneg := Sneg.biUnion (MaskSelector.mask supp)
  by_cases hLboth : (∃ L c, MaskSelector.left L c ∈ Spos) ∧ (∃ L c, MaskSelector.left L c ∈ Sneg)
  · obtain ⟨⟨L₀, c₀, hL0p⟩, ⟨L₁, c₁, hL1n⟩⟩ := hLboth
    have heq01 : MaskSelector.left L₀ c₀ = MaskSelector.left L₁ c₁ := by
      rcases hcompat _ hL0p _ hL1n with h | h; exact h; exact h.elim
    have hL0n : MaskSelector.left L₀ c₀ ∈ Sneg := heq01 ▸ hL1n
    by_cases hRboth : (∃ R d, MaskSelector.right R d ∈ Spos) ∧ (∃ R d, MaskSelector.right R d ∈ Sneg)
    · obtain ⟨⟨R₀, d₀, hR0p⟩, ⟨R₁, d₁, hR1n⟩⟩ := hRboth
      have heqR : MaskSelector.right R₀ d₀ = MaskSelector.right R₁ d₁ := by
        rcases hcompat _ hR0p _ hR1n with h | h; exact h; exact h.elim
      have hR0n : MaskSelector.right R₀ d₀ ∈ Sneg := heqR ▸ hR1n
      have hLR : (supp L₀.1 ∪ supp R₀.1).card ≤ bound := by
        rcases hcompat _ hL0p _ hR0n with h | ⟨_, hcard⟩; cases h; exact hcard
      have hsub : Bpos ∩ Bneg ⊆ supp L₀.1 ∪ supp R₀.1 := by
        intro x hx
        obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
        cases s with
        | left L c =>
          have hsEq : MaskSelector.left L c = MaskSelector.left L₀ c₀ := by
            rcases hcompat _ hs _ hL0n with h | h; exact h; exact h.elim
          have hL : L = L₀ := by cases hsEq; rfl
          exact Finset.mem_union_left _ (hL ▸ hxs)
        | right R d =>
          have hsEq : MaskSelector.right R d = MaskSelector.right R₀ d₀ := by
            rcases hcompat _ hs _ hR0n with h | h; exact h; exact h.elim
          have hR : R = R₀ := by cases hsEq; rfl
          exact Finset.mem_union_right _ (hR ▸ hxs)
      exact le_trans (Finset.card_le_card hsub) hLR
    · rw [not_and_or] at hRboth
      rcases hRboth with hnoRp | hnoRn
      · push Not at hnoRp
        have hsub : Bpos ∩ Bneg ⊆ supp L₀.1 := by
          intro x hx
          obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
          cases s with
          | left L c =>
            have hsEq : MaskSelector.left L c = MaskSelector.left L₀ c₀ := by
              rcases hcompat _ hs _ hL0n with h | h; exact h; exact h.elim
            have hL : L = L₀ := by cases hsEq; rfl
            exact hL ▸ hxs
          | right R d => exact (hnoRp R d hs).elim
        exact le_trans (Finset.card_le_card hsub) (hvalid_pos _ hL0p)
      · push Not at hnoRn
        have hsub : Bpos ∩ Bneg ⊆ supp L₀.1 := by
          intro x hx
          obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2
          cases s with
          | left L c =>
            have hsEq : MaskSelector.left L₀ c₀ = MaskSelector.left L c := by
              rcases hcompat _ hL0p _ hs with h | h; exact h; exact h.elim
            have hL : L = L₀ := by cases hsEq; rfl
            exact hL ▸ hxs
          | right R d => exact (hnoRn R d hs).elim
        exact le_trans (Finset.card_le_card hsub) (hvalid_pos _ hL0p)
  · by_cases hRboth : (∃ R d, MaskSelector.right R d ∈ Spos) ∧ (∃ R d, MaskSelector.right R d ∈ Sneg)
    · obtain ⟨⟨R₀, d₀, hR0p⟩, ⟨R₁, d₁, hR1n⟩⟩ := hRboth
      have heqR : MaskSelector.right R₀ d₀ = MaskSelector.right R₁ d₁ := by
        rcases hcompat _ hR0p _ hR1n with h | h; exact h; exact h.elim
      have hR0n : MaskSelector.right R₀ d₀ ∈ Sneg := heqR ▸ hR1n
      rw [not_and_or] at hLboth
      rcases hLboth with hnoLp | hnoLn
      · push Not at hnoLp
        have hsub : Bpos ∩ Bneg ⊆ supp R₀.1 := by
          intro x hx
          obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
          cases s with
          | left L c => exact (hnoLp L c hs).elim
          | right R d =>
            have hsEq : MaskSelector.right R d = MaskSelector.right R₀ d₀ := by
              rcases hcompat _ hs _ hR0n with h | h; exact h; exact h.elim
            have hR : R = R₀ := by cases hsEq; rfl
            exact hR ▸ hxs
        exact le_trans (Finset.card_le_card hsub) (hvalid_pos _ hR0p)
      · push Not at hnoLn
        have hsub : Bpos ∩ Bneg ⊆ supp R₀.1 := by
          intro x hx
          obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2
          cases s with
          | left L c => exact (hnoLn L c hs).elim
          | right R d =>
            have hsEq : MaskSelector.right R₀ d₀ = MaskSelector.right R d := by
              rcases hcompat _ hR0p _ hs with h | h; exact h; exact h.elim
            have hR : R = R₀ := by cases hsEq; rfl
            exact hR ▸ hxs
        exact le_trans (Finset.card_le_card hsub) (hvalid_pos _ hR0p)
    · obtain ⟨sp0, hsp0⟩ := hpos_ne
      obtain ⟨sn0, hsn0⟩ := hneg_ne
      cases sp0 with
      | left L₀ c₀ =>
        have hnoLn : ∀ L c, MaskSelector.left L c ∉ Sneg := fun L c h => hLboth ⟨⟨L₀, c₀, hsp0⟩, ⟨L, c, h⟩⟩
        cases sn0 with
        | left L' c' => exact (hnoLn L' c' hsn0).elim
        | right R₀ d₀ =>
          have hnoRp : ∀ R d, MaskSelector.right R d ∉ Spos := fun R d h => hRboth ⟨⟨R, d, h⟩, ⟨R₀, d₀, hsn0⟩⟩
          by_cases hLuniq : ∀ L c, MaskSelector.left L c ∈ Spos → L = L₀
          · have hsub : Bpos ∩ Bneg ⊆ supp L₀.1 := by
              intro x hx
              obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
              cases s with
              | left L c => exact (hLuniq L c hs) ▸ hxs
              | right R d => exact (hnoRp R d hs).elim
            exact le_trans (Finset.card_le_card hsub) (hvalid_pos _ hsp0)
          · push Not at hLuniq
            obtain ⟨L₁, c₁, hL1p, hLne⟩ := hLuniq
            have hsub : Bpos ∩ Bneg ⊆ supp R₀.1 := by
              intro x hx
              obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2
              cases s with
              | left L c => exact (hnoLn L c hs).elim
              | right R d =>
                have hc00 : maskAlgCompat L₀ R₀ := by rcases hcompat _ hsp0 _ hsn0 with h | ⟨h, _⟩; cases h; exact h
                have hc10 : maskAlgCompat L₁ R₀ := by rcases hcompat _ hL1p _ hsn0 with h | ⟨h, _⟩; cases h; exact h
                have hc01 : maskAlgCompat L₀ R := by rcases hcompat _ hsp0 _ hs with h | ⟨h, _⟩; cases h; exact h
                have hc11 : maskAlgCompat L₁ R := by rcases hcompat _ hL1p _ hs with h | ⟨h, _⟩; cases h; exact h
                exact (mask_no_four_cycle hLne.symm hc00 hc10 hc01 hc11) ▸ hxs
            exact le_trans (Finset.card_le_card hsub) (hvalid_neg _ hsn0)
      | right R₀ d₀ =>
        have hnoRn : ∀ R d, MaskSelector.right R d ∉ Sneg := fun R d h => hRboth ⟨⟨R₀, d₀, hsp0⟩, ⟨R, d, h⟩⟩
        cases sn0 with
        | right R' d' => exact (hnoRn R' d' hsn0).elim
        | left L₀ c₀ =>
          have hnoLp : ∀ L c, MaskSelector.left L c ∉ Spos := fun L c h => hLboth ⟨⟨L, c, h⟩, ⟨L₀, c₀, hsn0⟩⟩
          by_cases hLuniq : ∀ L c, MaskSelector.left L c ∈ Sneg → L = L₀
          · have hsub : Bpos ∩ Bneg ⊆ supp L₀.1 := by
              intro x hx
              obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2
              cases s with
              | left L c => exact (hLuniq L c hs) ▸ hxs
              | right R d => exact (hnoRn R d hs).elim
            exact le_trans (Finset.card_le_card hsub) (hvalid_neg _ hsn0)
          · push Not at hLuniq
            obtain ⟨L₁, c₁, hL1n, hLne⟩ := hLuniq
            have hsub : Bpos ∩ Bneg ⊆ supp R₀.1 := by
              intro x hx
              obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
              cases s with
              | left L c => exact (hnoLp L c hs).elim
              | right R d =>
                have hc00 : maskAlgCompat L₀ R₀ := by rcases hcompat _ hsp0 _ hsn0 with h | ⟨h, _⟩; cases h; exact h
                have hc10 : maskAlgCompat L₁ R₀ := by rcases hcompat _ hsp0 _ hL1n with h | ⟨h, _⟩; cases h; exact h
                have hc01 : maskAlgCompat L₀ R := by rcases hcompat _ hs _ hsn0 with h | ⟨h, _⟩; cases h; exact h
                have hc11 : maskAlgCompat L₁ R := by rcases hcompat _ hs _ hL1n with h | ⟨h, _⟩; cases h; exact h
                exact (mask_no_four_cycle hLne.symm hc00 hc10 hc01 hc11) ▸ hxs
            exact le_trans (Finset.card_le_card hsub) (hvalid_pos _ hsp0)

theorem section13_markov_unmarked_compatible_pair {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (BadMark : Ω → Prop) [DecidablePred BadMark]
    (size : Ω → ℕ) {D θ : ℝ} (hD : 0 < D) (hθ : θ ≤ 1 / 16)
    (hBad_frac : 8 * (Finset.univ.filter BadMark).card ≤ Fintype.card Ω)
    (havg : ∑ ω : Ω, (size ω : ℝ) ≤ (1 / 2 + θ) * D * (Fintype.card Ω : ℝ)) :
    ∃ ω : Ω, ¬ BadMark ω ∧ (size ω : ℝ) ≤ (3 / 4) * D := by
  classical
  by_contra hnone; push Not at hnone
  let Good := Finset.univ.filter (fun ω : Ω => ¬ BadMark ω)
  have hpart : (Finset.univ.filter BadMark).card + Good.card = Fintype.card Ω := by
    have hdisj : Disjoint (Finset.univ.filter BadMark) Good :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Finset.univ.filter BadMark ∪ Good = Finset.univ := by ext ω; simp [Good, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hGood_geR : (7 / 8 : ℝ) * (Fintype.card Ω : ℝ) ≤ (Good.card : ℝ) := by
    have : 7 * (Fintype.card Ω : ℝ) ≤ 8 * (Good.card : ℝ) := by exact_mod_cast (by omega : 7 * Fintype.card Ω ≤ 8 * Good.card)
    linarith
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hGood_nonempty : Good.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have : Good.card = 0 := by simp [hemp]
    have := Fintype.card_pos (α := Ω); omega
  have hsum_gt : (3 / 4 : ℝ) * D * (Good.card : ℝ) < ∑ ω ∈ Good, (size ω : ℝ) := by
    have hconst : (3 / 4 : ℝ) * D * (Good.card : ℝ) = ∑ _ω ∈ Good, ((3 / 4 : ℝ) * D) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hconst]
    exact Finset.sum_lt_sum_of_nonempty hGood_nonempty fun ω hω => hnone ω (Finset.mem_filter.mp hω).2
  have hsum_le : ∑ ω ∈ Good, (size ω : ℝ) ≤ ∑ ω : Ω, (size ω : ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg fun ω => Nat.cast_nonneg (size ω)
  have hlow : (21 / 32 : ℝ) * D * (Fintype.card Ω : ℝ) < ∑ ω : Ω, (size ω : ℝ) := by
    have h1 : (21 / 32 : ℝ) * D * (Fintype.card Ω : ℝ) ≤ (3 / 4 : ℝ) * D * (Good.card : ℝ) := by
      rw [show (21 / 32 : ℝ) * D * (Fintype.card Ω : ℝ) = ((3 / 4 : ℝ) * D) * ((7 / 8 : ℝ) * (Fintype.card Ω : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hGood_geR (by positivity)
    linarith
  have hDΩ : 0 < D * (Fintype.card Ω : ℝ) := mul_pos hD hΩ_pos
  nlinarith

/-- Concrete binary-string support map on `GaloisField 2 D` (`D ≥ 1`) via a `ZMod 2`-linear
equivalence `GaloisField 2 D ≃ₗ[ZMod 2] (Fin D → ZMod 2)`, proving the exact Section 13 cover
existence lemma. -/
theorem galois_mask_cover_exists (D h : ℕ) (hD : 1 ≤ D) (hh : 1 ≤ h) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Fintype K) (_ : DecidableEq K)
      (supp : K → Finset (Fin D)),
      Fintype.card K = 2 ^ D ∧
      ∀ (F_set : Finset (Fin D)), (F_set.card : ℝ) ≤ 2 * (1 / 2 ^ 42 : ℝ) * (D : ℝ) →
        ∀ (BadMark : (K × K × K) × Fin h → Prop) [DecidablePred BadMark],
          8 * (Finset.univ.filter BadMark).card ≤ Fintype.card ((K × K × K) × Fin h) →
          ∃ (L R : K × K × K) (c : Fin h),
            ¬ BadMark (L, c) ∧
            maskAlgCompat L R ∧
            F_set ⊆ supp L.1 ∪ supp R.1 ∧
            (supp L.1 ∪ supp R.1).card ≤ 3 * D / 4 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero D := ⟨by omega⟩
  let K := GaloisField 2 D
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ D := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 D (by omega)
  have hfinrank : Module.finrank (ZMod 2) K = D := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card 2, hcardK] at h1
    exact (Nat.pow_right_injective (by omega : 2 ≤ 2) h1).symm
  let e : K ≃ₗ[ZMod 2] (Fin D → ZMod 2) :=
    (Module.finBasisOfFinrankEq (ZMod 2) K hfinrank).equivFun
  let supp (u : K) : Finset (Fin D) := Finset.univ.filter (fun i : Fin D => e u i ≠ 0)
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, supp, hcardK, ?_⟩
  intro F_set hF_le BadMark _ hBad_frac
  let F_vec : Fin D → ZMod 2 := fun i => if i ∈ F_set then 1 else 0
  let F_elem : K := e.symm F_vec
  have heF : e F_elem = F_vec := e.apply_symm_apply F_vec
  -- Step 1: For every `u : K`, `F_set ⊆ supp u ∪ supp (u + F_elem)`.
  have hcov : ∀ u : K, F_set ⊆ supp u ∪ supp (u + F_elem) := by
    intro u i hi
    by_cases h0 : e u i = 0
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      rw [map_add, Pi.add_apply, h0, zero_add, heF]
      simp [F_vec, hi]
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
  -- Step 2: Exact average of `|(supp u) ∪ (supp (u + F_elem))|` over `u : K`.
  have hsum_u : ∑ u : K, ((supp u ∪ supp (u + F_elem)).card : ℝ) =
      ((D : ℝ) + (F_set.card : ℝ)) / 2 * (Fintype.card K : ℝ) := by
    have hcard_eq : ∀ u : K, ((supp u ∪ supp (u + F_elem)).card : ℝ) =
        ∑ i : Fin D, if i ∈ supp u ∪ supp (u + F_elem) then (1 : ℝ) else 0 := by
      intro u; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hcard_eq]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin D,
        ∑ u : K, (if i ∈ supp u ∪ supp (u + F_elem) then (1 : ℝ) else 0) =
        if i ∈ F_set then (Fintype.card K : ℝ) else (Fintype.card K : ℝ) / 2 := by
      intro i
      by_cases hi : i ∈ F_set
      · simp only [hi, ↓reduceIte]
        calc ∑ u : K, (if i ∈ supp u ∪ supp (u + F_elem) then (1 : ℝ) else 0)
            = ∑ _u : K, (1 : ℝ) := Finset.sum_congr rfl fun u _ => by simp [hcov u hi]
          _ = (Fintype.card K : ℝ) := by simp
      · simp only [hi, ↓reduceIte]
        have hz2_dich : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hz2_11 : (1 : ZMod 2) + 1 ≠ 1 := by simp [CharTwo.add_self_eq_zero]
        have hz2_01 : (0 : ZMod 2) + 1 = 1 := zero_add 1
        have hiff : ∀ u : K, i ∈ supp u ∪ supp (u + F_elem) ↔ e u i = 1 := by
          intro u
          have hadd : e (u + F_elem) i = e u i := by
            rw [map_add, Pi.add_apply, heF]; simp [F_vec, hi]
          simp only [Finset.mem_union, supp, Finset.mem_filter, Finset.mem_univ, true_and, hadd, or_self]
          rcases hz2_dich (e u i) with h0 | h1
          · simp [h0]
          · simp [h1]
        -- Exactly half of `v : Fin D → ZMod 2` have `v i = 1`.
        have hhalf : 2 * (Finset.univ.filter (fun u : K => e u i = 1)).card = Fintype.card K := by
          let flip : K ≃ K :=
            { toFun := fun u => u + e.symm (Pi.single i (1 : ZMod 2))
              invFun := fun u => u + e.symm (Pi.single i (1 : ZMod 2))
              left_inv := fun u => by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              right_inv := fun u => by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] }
          have hbij : (Finset.univ.filter (fun u : K => e u i = 1)).card =
              (Finset.univ.filter (fun u : K => e u i ≠ 1)).card := by
            refine Finset.card_bij (fun u _ => flip u) ?_ ?_ ?_
            · intro u hu
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hu1 : e u i = 1 := (Finset.mem_filter.mp hu).2
              change e (u + e.symm (Pi.single i (1 : ZMod 2))) i ≠ 1
              rw [map_add, Pi.add_apply, LinearEquiv.apply_symm_apply, Pi.single_eq_same, hu1]
              exact hz2_11
            · intro u₁ _ u₂ _ h; exact flip.injective h
            · intro v hv
              refine ⟨flip v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, flip.left_inv v⟩
              have hv0 : e v i ≠ 1 := (Finset.mem_filter.mp hv).2
              have hv_eq : e v i = 0 := by
                rcases hz2_dich (e v i) with h0 | h1; exact h0; exact (hv0 h1).elim
              change e (v + e.symm (Pi.single i (1 : ZMod 2))) i = 1
              rw [map_add, Pi.add_apply, LinearEquiv.apply_symm_apply, Pi.single_eq_same, hv_eq]
              exact hz2_01
          have hpart : (Finset.univ.filter (fun u : K => e u i = 1)).card +
              (Finset.univ.filter (fun u : K => e u i ≠ 1)).card = Fintype.card K := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
            have hun : Finset.univ.filter (fun u : K => e u i = 1) ∪
                Finset.univ.filter (fun u : K => e u i ≠ 1) = Finset.univ := by ext u; simp [em]
            rw [hun, Finset.card_univ]
          omega
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hfeq : Finset.univ.filter (fun u : K => i ∈ supp u ∪ supp (u + F_elem)) =
            Finset.univ.filter (fun u : K => e u i = 1) := by ext u; simp [hiff]
        rw [hfeq]
        have hhalfR : 2 * ((Finset.univ.filter (fun u : K => e u i = 1)).card : ℝ) = (Fintype.card K : ℝ) := by
          exact_mod_cast hhalf
        linarith
    simp_rw [hcoord]
    have hsplit : ∑ i : Fin D, (if i ∈ F_set then (Fintype.card K : ℝ) else (Fintype.card K : ℝ) / 2) =
        ∑ i : Fin D, ((Fintype.card K : ℝ) / 2 + if i ∈ F_set then (Fintype.card K : ℝ) / 2 else 0) := by
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hFf : Finset.univ.filter (fun i : Fin D => i ∈ F_set) = F_set := by ext i; simp
    rw [hFf]; ring
  -- Step 3: Lift to `Ω = (K × K × K) × Fin h` and apply `section13_markov_unmarked_compatible_pair`.
  let Ω := (K × K × K) × Fin h
  have : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
  have : Nonempty Ω := inferInstance
  let size (ω : Ω) : ℕ := (supp ω.1.1 ∪ supp (ω.1.1 + F_elem)).card
  have havg : ∑ ω : Ω, (size ω : ℝ) ≤ (1 / 2 + (1 / 2 ^ 42 : ℝ)) * (D : ℝ) * (Fintype.card Ω : ℝ) := by
    have hsum_Ω : ∑ ω : Ω, (size ω : ℝ) =
        ((D : ℝ) + (F_set.card : ℝ)) / 2 * (Fintype.card Ω : ℝ) := by
      dsimp only [Ω, size]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_u]
      simp only [Fintype.card_prod, Nat.cast_mul]; ring
    rw [hsum_Ω]
    have hΩnn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
    have h1 : ((D : ℝ) + (F_set.card : ℝ)) / 2 ≤ (1 / 2 + (1 / 2 ^ 42 : ℝ)) * (D : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right h1 hΩnn
  obtain ⟨⟨L, c⟩, hnotBad, hsize⟩ :=
    section13_markov_unmarked_compatible_pair BadMark size (by exact_mod_cast hD) (by norm_num) hBad_frac havg
  refine ⟨L, maskCoverEquiv F_elem L, c, hnotBad, maskCoverEquiv_compat F_elem L, hcov L.1, ?_⟩
  have hnat : 4 * (supp L.1 ∪ supp (L.1 + F_elem)).card ≤ 3 * D := by
    have : (4 : ℝ) * ((supp L.1 ∪ supp (L.1 + F_elem)).card : ℝ) ≤ (3 : ℝ) * (D : ℝ) := by
      dsimp only [size] at hsize; linarith
    exact_mod_cast this
  change (supp L.1 ∪ supp (L.1 + F_elem)).card ≤ 3 * D / 4
  omega

/-! ### Section 6: Common Bipartite Graph Construction (Section 8–9) -/

abbrev SideV (T U : ℕ) (Sel : Type) (G : ℕ) := (Fin T × Fin U) ⊕ Sel ⊕ Fin G
abbrev CommonV (T U : ℕ) (Sel : Type) (G : ℕ) := SideV T U Sel G ⊕ SideV T U Sel G

structure CommonGraphData (T U M D : ℕ) (Sel : Type) (G : ℕ) where
  posGrp : Fin M → Fin D → Fin T
  negGrp : Fin M → Fin D → Fin T
  posGrp_inj : ∀ m, Function.Injective (posGrp m)
  negGrp_inj : ∀ m, Function.Injective (negGrp m)
  edgeAdj : (Fin T × Fin U) → (Fin T × Fin U) → Prop
  induced_mode : ∀ m (c₁ c₂ : Fin D) (u₁ u₂ : Fin U),
    c₁ ≠ c₂ → ¬ edgeAdj (posGrp m c₁, u₁) (negGrp m c₂, u₂)
  selMode : Sel → Fin M
  selSupp : Sel → Finset (Fin D)
  selConflict : Sel → Sel → Prop

def commonBipAdj {T U M D G : ℕ} {Sel : Type} (cfg : CommonGraphData T U M D Sel G) :
    SideV T U Sel G → SideV T U Sel G → Prop
  | Sum.inl p, Sum.inl q => cfg.edgeAdj p q
  | Sum.inr (Sum.inl s), Sum.inl q =>
      (∀ c : Fin D, q.1 ≠ cfg.negGrp (cfg.selMode s) c) ∨
      (∃ c ∈ cfg.selSupp s, q.1 = cfg.negGrp (cfg.selMode s) c)
  | Sum.inl p, Sum.inr (Sum.inl s) =>
      (∀ c : Fin D, p.1 ≠ cfg.posGrp (cfg.selMode s) c) ∨
      (∃ c ∈ cfg.selSupp s, p.1 = cfg.posGrp (cfg.selMode s) c)
  | Sum.inr (Sum.inl s₁), Sum.inr (Sum.inl s₂) =>
      cfg.selMode s₁ ≠ cfg.selMode s₂ ∨ cfg.selConflict s₁ s₂
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
  | _, _ => False

def commonGraph {T U M D G : ℕ} {Sel : Type} (cfg : CommonGraphData T U M D Sel G) :
    SimpleGraph (CommonV T U Sel G) where
  Adj u v :=
    match u, v with
    | Sum.inl p, Sum.inr q => commonBipAdj cfg p q
    | Sum.inr q, Sum.inl p => commonBipAdj cfg p q
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

def cellGraph {T U M D G : ℕ} {Sel : Type} (cfg : CommonGraphData T U M D Sel G)
    (m : Fin M) (c : Fin D) : SimpleGraph (Fin U ⊕ Fin U) where
  Adj u v :=
    match u, v with
    | Sum.inl u₁, Sum.inr u₂ => cfg.edgeAdj (cfg.posGrp m c, u₁) (cfg.negGrp m c, u₂)
    | Sum.inr u₂, Sum.inl u₁ => cfg.edgeAdj (cfg.posGrp m c, u₁) (cfg.negGrp m c, u₂)
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

theorem commonGraph_maxIndep_card_ge {T U M D G a : ℕ} {Sel : Type}
    [Fintype Sel] [DecidableEq Sel]
    (cfg : CommonGraphData T U M D Sel G) (haU : a ≤ U)
    (hcell_i : ∀ m (c : Fin D) (S : Finset (Fin U ⊕ Fin U)),
      Maximal (fun t : Finset (Fin U ⊕ Fin U) => (cellGraph cfg m c).IsIndepSet (t : Set _)) S →
      a ≤ S.card)
    (hbound : ∀ m (Spos Sneg : Finset Sel), Spos.Nonempty → Sneg.Nonempty →
      (∀ s ∈ Spos, cfg.selMode s = m) → (∀ s ∈ Sneg, cfg.selMode s = m) →
      (∀ s₁ ∈ Spos, ∀ s₂ ∈ Sneg, ¬ cfg.selConflict s₁ s₂) →
      ((Spos.biUnion cfg.selSupp) ∩ (Sneg.biUnion cfg.selSupp)).card ≤ 3 * D / 4)
    {I : Finset (CommonV T U Sel G)}
    (hI : Maximal (fun t : Finset _ => (commonGraph cfg).IsIndepSet (t : Set _)) I) :
    min G (a * (D - 3 * D / 4)) ≤ I.card := by
  classical
  let Spos : Finset Sel := Finset.univ.filter (fun s => Sum.inl (Sum.inr (Sum.inl s)) ∈ I)
  let Sneg : Finset Sel := Finset.univ.filter (fun s => Sum.inr (Sum.inr (Sum.inl s)) ∈ I)
  by_cases hpos_e : Spos = ∅
  · let Gneg : Finset (CommonV T U Sel G) :=
      (Finset.univ : Finset (Fin G)).image (fun g => Sum.inr (Sum.inr (Sum.inr g)))
    have hGsub : Gneg ⊆ I := by
      intro x hx; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx; by_contra hnot
      have hins : (commonGraph cfg).IsIndepSet
          ((insert (Sum.inr (Sum.inr (Sum.inr g))) I : Finset _) : Set _) := by
        intro u hu v hv huv hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        have hno : ∀ w ∈ I, ¬ (commonGraph cfg).Adj (Sum.inr (Sum.inr (Sum.inr g))) w := by
          intro w hw hgw
          rcases w with (p | (s | g')) | _
          · exact hgw
          · have hs : s ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hw⟩
            rw [hpos_e] at hs; exact Finset.notMem_empty s hs
          · exact hgw
          · exact hgw
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact huv rfl
        · exact hno v hv hadj
        · exact hno u hu hadj.symm
        · exact hI.1 hu hv huv hadj
      exact hnot (hI.2 hins (Finset.subset_insert _ I) (Finset.mem_insert_self _ I))
    have hcard : Gneg.card = G := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))),
          Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hGsub; omega
  · by_cases hneg_e : Sneg = ∅
    · let Gpos : Finset (CommonV T U Sel G) :=
        (Finset.univ : Finset (Fin G)).image (fun g => Sum.inl (Sum.inr (Sum.inr g)))
      have hGsub : Gpos ⊆ I := by
        intro x hx; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx; by_contra hnot
        have hins : (commonGraph cfg).IsIndepSet
            ((insert (Sum.inl (Sum.inr (Sum.inr g))) I : Finset _) : Set _) := by
          intro u hu v hv huv hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
          have hno : ∀ w ∈ I, ¬ (commonGraph cfg).Adj (Sum.inl (Sum.inr (Sum.inr g))) w := by
            intro w hw hgw
            rcases w with _ | (q | (s | g'))
            · exact hgw
            · exact hgw
            · have hs : s ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hw⟩
              rw [hneg_e] at hs; exact Finset.notMem_empty s hs
            · exact hgw
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact huv rfl
          · exact hno v hv hadj
          · exact hno u hu hadj.symm
          · exact hI.1 hu hv huv hadj
        exact hnot (hI.2 hins (Finset.subset_insert _ I) (Finset.mem_insert_self _ I))
      have hcard : Gpos.card = G := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))),
            Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hGsub; omega
    · obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hpos_e
      obtain ⟨s₁, hs₁⟩ := Finset.nonempty_iff_ne_empty.mpr hneg_e
      let m₀ : Fin M := cfg.selMode s₀
      have hpos_mode : ∀ s ∈ Spos, cfg.selMode s = m₀ := fun s hs => by
        have h1 : cfg.selMode s = cfg.selMode s₁ := by
          by_contra hne
          exact hI.1 (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hs₁).2 (by simp) (Or.inl hne)
        have h2 : cfg.selMode s₀ = cfg.selMode s₁ := by
          by_contra hne
          exact hI.1 (Finset.mem_filter.mp hs₀).2 (Finset.mem_filter.mp hs₁).2 (by simp) (Or.inl hne)
        exact h1.trans h2.symm
      have hneg_mode : ∀ s ∈ Sneg, cfg.selMode s = m₀ := fun s hs => by
        by_contra hne
        exact hI.1 (Finset.mem_filter.mp hs₀).2 (Finset.mem_filter.mp hs).2 (by simp) (Or.inl (Ne.symm hne))
      have hno_conf : ∀ sp ∈ Spos, ∀ sn ∈ Sneg, ¬ cfg.selConflict sp sn := fun sp hsp sn hsn hconf =>
        hI.1 (Finset.mem_filter.mp hsp).2 (Finset.mem_filter.mp hsn).2 (by simp) (Or.inr hconf)
      have hpos_active : ∀ p : Fin T × Fin U, Sum.inl (Sum.inl p) ∈ I →
          ∃ c : Fin D, p.1 = cfg.posGrp m₀ c := fun p hp => by
        by_contra hnone; push Not at hnone
        exact hI.1 hp (Finset.mem_filter.mp hs₁).2 (by simp) (Or.inl (fun c => (hneg_mode s₁ hs₁).symm ▸ hnone c))
      have hneg_active : ∀ q : Fin T × Fin U, Sum.inr (Sum.inl q) ∈ I →
          ∃ c : Fin D, q.1 = cfg.negGrp m₀ c := fun q hq => by
        by_contra hnone; push Not at hnone
        exact hI.1 (Finset.mem_filter.mp hs₀).2 hq (by simp) (Or.inl hnone)
      let Bpos := Spos.biUnion cfg.selSupp
      let Bneg := Sneg.biUnion cfg.selSupp
      let GoodC := Finset.univ \ (Bpos ∩ Bneg)
      have hGoodC_card : D - 3 * D / 4 ≤ GoodC.card := by
        have hle := hbound m₀ Spos Sneg ⟨s₀, hs₀⟩ ⟨s₁, hs₁⟩ hpos_mode hneg_mode hno_conf
        change (Bpos ∩ Bneg).card ≤ 3 * D / 4 at hle
        have hdiff : GoodC.card = D - (Bpos ∩ Bneg).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        rw [hdiff]; omega
      let emb (c : Fin D) : Fin U ⊕ Fin U → CommonV T U Sel G
        | Sum.inl u => Sum.inl (Sum.inl (cfg.posGrp m₀ c, u))
        | Sum.inr u => Sum.inr (Sum.inl (cfg.negGrp m₀ c, u))
      have hemb_inj : ∀ c, Function.Injective (emb c) := fun c x y h => by
        cases x <;> cases y <;> simp only [emb] at h
        · exact congrArg Sum.inl (congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h)))
        · cases h
        · cases h
        · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h)))
      let Icell (c : Fin D) := Finset.univ.filter (fun x => emb c x ∈ I)
      have hcell_ge : ∀ c ∈ GoodC, a ≤ (Icell c).card := by
        intro c hc
        have hnot_both : ¬ (c ∈ Bpos ∧ c ∈ Bneg) := fun h =>
          (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mpr h)
        by_cases hcP : c ∈ Bpos
        · have hcN : c ∉ Bneg := fun h => hnot_both ⟨hcP, h⟩
          obtain ⟨sp, hsp, hcsp⟩ := Finset.mem_biUnion.mp hcP
          have hno_neg_c : ∀ u : Fin U, Sum.inr (Sum.inl (cfg.negGrp m₀ c, u)) ∉ I := fun u hmem =>
            hI.1 (Finset.mem_filter.mp hsp).2 hmem (by simp) (Or.inr ⟨c, hcsp, (hpos_mode sp hsp).symm ▸ rfl⟩)
          have hall_pos : ∀ u : Fin U, Sum.inl u ∈ Icell c := fun u => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hnot
            have hins : (commonGraph cfg).IsIndepSet
                ((insert (Sum.inl (Sum.inl (cfg.posGrp m₀ c, u))) I : Finset _) : Set _) := by
              intro x hx y hy hxy hadj
              simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
              have hno : ∀ w ∈ I, ¬ (commonGraph cfg).Adj (Sum.inl (Sum.inl (cfg.posGrp m₀ c, u))) w := by
                intro w hw hwu
                rcases w with _ | (q | (sn | _))
                · exact hwu
                · obtain ⟨c', hc'⟩ := hneg_active q hw
                  by_cases hcc' : c = c'
                  · subst hcc'
                    have hqeq : q = (cfg.negGrp m₀ c, q.2) := Prod.ext hc' rfl
                    rw [hqeq] at hw; exact hno_neg_c q.2 hw
                  · exact cfg.induced_mode m₀ c c' u q.2 hcc' (hc' ▸ hwu)
                · have hsn : sn ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ sn, hw⟩
                  have hmn : cfg.selMode sn = m₀ := hneg_mode sn hsn
                  rcases hwu with h1 | ⟨c', hc's, hc'eq⟩
                  · exact h1 c (hmn.symm ▸ rfl)
                  · rw [hmn] at hc'eq
                    exact hcN (Finset.mem_biUnion.mpr ⟨sn, hsn, (cfg.posGrp_inj m₀ hc'eq) ▸ hc's⟩)
                · exact hwu
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact hxy rfl
              · exact hno y hy hadj
              · exact hno x hx hadj.symm
              · exact hI.1 hx hy hxy hadj
            exact hnot (hI.2 hins (Finset.subset_insert _ I) (Finset.mem_insert_self _ I))
          have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin U)).image Sum.inl ⊆ Icell c from
            fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact hall_pos u)
          rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin] at hle
          omega
        · by_cases hcN : c ∈ Bneg
          · obtain ⟨sn, hsn, hcsn⟩ := Finset.mem_biUnion.mp hcN
            have hno_pos_c : ∀ u : Fin U, Sum.inl (Sum.inl (cfg.posGrp m₀ c, u)) ∉ I := fun u hmem =>
              hI.1 hmem (Finset.mem_filter.mp hsn).2 (by simp) (Or.inr ⟨c, hcsn, (hneg_mode sn hsn).symm ▸ rfl⟩)
            have hall_neg : ∀ u : Fin U, Sum.inr u ∈ Icell c := fun u => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              by_contra hnot
              have hins : (commonGraph cfg).IsIndepSet
                  ((insert (Sum.inr (Sum.inl (cfg.negGrp m₀ c, u))) I : Finset _) : Set _) := by
                intro x hx y hy hxy hadj
                simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
                have hno : ∀ w ∈ I, ¬ (commonGraph cfg).Adj (Sum.inr (Sum.inl (cfg.negGrp m₀ c, u))) w := by
                  intro w hw hwu
                  rcases w with (p | (sp | _)) | _
                  · obtain ⟨c', hc'⟩ := hpos_active p hw
                    by_cases hcc' : c' = c
                    · subst hcc'
                      have hpeq : p = (cfg.posGrp m₀ c', p.2) := Prod.ext hc' rfl
                      rw [hpeq] at hw; exact hno_pos_c p.2 hw
                    · exact cfg.induced_mode m₀ c' c p.2 u hcc' (hc' ▸ hwu)
                  · have hsp : sp ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ sp, hw⟩
                    have hmp : cfg.selMode sp = m₀ := hpos_mode sp hsp
                    rcases hwu with h1 | ⟨c', hc's, hc'eq⟩
                    · exact h1 c (hmp.symm ▸ rfl)
                    · rw [hmp] at hc'eq
                      exact hcP (Finset.mem_biUnion.mpr ⟨sp, hsp, (cfg.negGrp_inj m₀ hc'eq) ▸ hc's⟩)
                  · exact hwu
                  · exact hwu
                rcases hx with rfl | hx <;> rcases hy with rfl | hy
                · exact hxy rfl
                · exact hno y hy hadj
                · exact hno x hx hadj.symm
                · exact hI.1 hx hy hxy hadj
              exact hnot (hI.2 hins (Finset.subset_insert _ I) (Finset.mem_insert_self _ I))
            have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin U)).image Sum.inr ⊆ Icell c from
              fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact hall_neg u)
            rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin] at hle
            omega
          · apply hcell_i m₀ c (Icell c)
            refine ⟨?_, ?_⟩
            · intro x hx y hy hxy hadj
              have hxI := (Finset.mem_filter.mp hx).2; have hyI := (Finset.mem_filter.mp hy).2
              have hne : emb c x ≠ emb c y := fun h => hxy (hemb_inj c h)
              cases x <;> cases y <;> [exact hadj; exact hI.1 hxI hyI hne hadj; exact hI.1 hxI hyI hne hadj; exact hadj]
            · intro t ht hsub x hx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
              by_contra hnot
              have hins : (commonGraph cfg).IsIndepSet ((insert (emb c x) I : Finset _) : Set _) := by
                intro u hu v hv huv hadj
                simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
                have hno : ∀ w ∈ I, ¬ (commonGraph cfg).Adj (emb c x) w := by
                  intro w hw hwx
                  cases x with
                  | inl u₁ =>
                    rcases w with _ | (q | (sn | _))
                    · exact hwx
                    · obtain ⟨c', hc'⟩ := hneg_active q hw
                      by_cases hcc' : c = c'
                      · subst hcc'
                        have hqeq : q = (cfg.negGrp m₀ c, q.2) := Prod.ext hc' rfl
                        rw [hqeq] at hw hwx
                        exact ht hx (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (Sum.inr q.2), hw⟩)) (by simp) hwx
                      · exact cfg.induced_mode m₀ c c' u₁ q.2 hcc' (hc' ▸ hwx)
                    · have hsn : sn ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ sn, hw⟩
                      have hmn : cfg.selMode sn = m₀ := hneg_mode sn hsn
                      rcases hwx with h1 | ⟨c', hc's, hc'eq⟩
                      · exact h1 c (hmn.symm ▸ rfl)
                      · rw [hmn] at hc'eq
                        exact hcN (Finset.mem_biUnion.mpr ⟨sn, hsn, (cfg.posGrp_inj m₀ hc'eq) ▸ hc's⟩)
                    · exact hwx
                  | inr u₂ =>
                    rcases w with (p | (sp | _)) | _
                    · obtain ⟨c', hc'⟩ := hpos_active p hw
                      by_cases hcc' : c' = c
                      · subst hcc'
                        have hpeq : p = (cfg.posGrp m₀ c', p.2) := Prod.ext hc' rfl
                        rw [hpeq] at hw hwx
                        exact ht hx (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (Sum.inl p.2), hw⟩)) (by simp) hwx
                      · exact cfg.induced_mode m₀ c' c p.2 u₂ hcc' (hc' ▸ hwx)
                    · have hsp : sp ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ sp, hw⟩
                      have hmp : cfg.selMode sp = m₀ := hpos_mode sp hsp
                      rcases hwx with h1 | ⟨c', hc's, hc'eq⟩
                      · exact h1 c (hmp.symm ▸ rfl)
                      · rw [hmp] at hc'eq
                        exact hcP (Finset.mem_biUnion.mpr ⟨sp, hsp, (cfg.negGrp_inj m₀ hc'eq) ▸ hc's⟩)
                    · exact hwx
                    · exact hwx
                rcases hu with rfl | hu <;> rcases hv with rfl | hv
                · exact huv rfl
                · exact hno v hv hadj
                · exact hno u hu hadj.symm
                · exact hI.1 hu hv huv hadj
              exact hnot (hI.2 hins (Finset.subset_insert _ I) (Finset.mem_insert_self _ I))
      have hdisj : Set.PairwiseDisjoint (GoodC : Set (Fin D)) (fun c => (Icell c).image (emb c)) := by
        intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨x₂, _, hEq⟩ := Finset.mem_image.mp hw₂
        cases x₁ <;> cases x₂ <;> simp only [emb] at hEq
        · exact hne (cfg.posGrp_inj m₀ (congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj hEq))).symm)
        · cases hEq
        · cases hEq
        · exact hne (cfg.negGrp_inj m₀ (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hEq))).symm)
      have hbi_sub : GoodC.biUnion (fun c => (Icell c).image (emb c)) ⊆ I := fun w hw => by
        obtain ⟨c, _, hwc⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwc
        exact (Finset.mem_filter.mp hx).2
      have hsum : a * (D - 3 * D / 4) ≤ I.card := by
        calc a * (D - 3 * D / 4) ≤ a * GoodC.card := Nat.mul_le_mul_left a hGoodC_card
          _ = ∑ _c ∈ GoodC, a := by simp [mul_comm]
          _ ≤ ∑ c ∈ GoodC, (Icell c).card := Finset.sum_le_sum hcell_ge
          _ = ∑ c ∈ GoodC, ((Icell c).image (emb c)).card :=
              Finset.sum_congr rfl fun c _ => (Finset.card_image_of_injective _ (hemb_inj c)).symm
          _ = (GoodC.biUnion (fun c => (Icell c).image (emb c))).card := (Finset.card_biUnion hdisj).symm
          _ ≤ I.card := Finset.card_le_card hbi_sub
      exact le_trans (min_le_right _ _) hsum

theorem commonGraph_witness_of_cover {T U M D G : ℕ} {Sel : Type}
    [Fintype Sel] [DecidableEq Sel]
    (cfg : CommonGraphData T U M D Sel G)
    (m₀ : Fin M) (S : Finset (CommonV T U Sel G)) (C : Finset Sel)
    (hC_ne : C.Nonempty)
    (hC_mode : ∀ s ∈ C, cfg.selMode s = m₀)
    (hC_noconf : ∀ s₁ ∈ C, ∀ s₂ ∈ C, ¬ cfg.selConflict s₁ s₂)
    (hC_unmarked : ∀ s ∈ C,
      Sum.inl (Sum.inr (Sum.inl s)) ∉ S ∧ Sum.inr (Sum.inr (Sum.inl s)) ∉ S)
    (W : Fin D → Finset (Fin U ⊕ Fin U))
    (hW_max : ∀ c : Fin D, c ∉ C.biUnion cfg.selSupp →
      Maximal (fun t : Finset (Fin U ⊕ Fin U) => (cellGraph cfg m₀ c).IsIndepSet (t : Set _)) (W c))
    (hW_both : ∀ c : Fin D, c ∉ C.biUnion cfg.selSupp →
      (∃ u : Fin U, Sum.inl u ∈ W c) ∧ (∃ u : Fin U, Sum.inr u ∈ W c))
    (hW_unmarked : ∀ c : Fin D, c ∉ C.biUnion cfg.selSupp →
      (∀ u : Fin U, Sum.inl u ∈ W c → Sum.inl (Sum.inl (cfg.posGrp m₀ c, u)) ∉ S) ∧
      (∀ u : Fin U, Sum.inr u ∈ W c → Sum.inr (Sum.inl (cfg.negGrp m₀ c, u)) ∉ S))
    (hdom_sel : ∀ s : Sel, cfg.selMode s = m₀ → s ∉ C →
      (∃ s' ∈ C, cfg.selConflict s s' ∧ cfg.selConflict s' s) ∨
      (∃ c ∈ cfg.selSupp s, c ∉ C.biUnion cfg.selSupp)) :
    ∃ I : Finset (CommonV T U Sel G),
      Maximal (fun t : Finset _ => (commonGraph cfg).IsIndepSet (t : Set _)) I ∧
      (∀ v ∈ I, v ∉ S) ∧
      (∃ p, Sum.inl p ∈ I) ∧ (∃ q, Sum.inr q ∈ I) := by
  classical
  let Covered := C.biUnion cfg.selSupp
  let Uncov := Finset.univ \ Covered
  let emb (c : Fin D) : Fin U ⊕ Fin U → CommonV T U Sel G
    | Sum.inl u => Sum.inl (Sum.inl (cfg.posGrp m₀ c, u))
    | Sum.inr u => Sum.inr (Sum.inl (cfg.negGrp m₀ c, u))
  let I : Finset (CommonV T U Sel G) :=
    (C.image (fun s => Sum.inl (Sum.inr (Sum.inl s)))) ∪
    (C.image (fun s => Sum.inr (Sum.inr (Sum.inl s)))) ∪
    (Uncov.biUnion (fun c => (W c).image (emb c)))
  have hmem_I : ∀ v ∈ I,
      (∃ s ∈ C, v = Sum.inl (Sum.inr (Sum.inl s))) ∨
      (∃ s ∈ C, v = Sum.inr (Sum.inr (Sum.inl s))) ∨
      (∃ c ∈ Uncov, ∃ u : Fin U, Sum.inl u ∈ W c ∧ v = Sum.inl (Sum.inl (cfg.posGrp m₀ c, u))) ∨
      (∃ c ∈ Uncov, ∃ u : Fin U, Sum.inr u ∈ W c ∧ v = Sum.inr (Sum.inl (cfg.negGrp m₀ c, u))) := by
    intro v hv
    simp only [I, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hv
    rcases hv with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨c, hc, x, hx, rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
    · cases x with
      | inl u => exact Or.inr (Or.inr (Or.inl ⟨c, hc, u, hx, rfl⟩))
      | inr u => exact Or.inr (Or.inr (Or.inr ⟨c, hc, u, hx, rfl⟩))
  have hIndep : (commonGraph cfg).IsIndepSet (I : Set _) := by
    intro a ha b hb _ hadj
    rcases hmem_I a ha with ⟨sa, hsa, rfl⟩ | ⟨sa, hsa, rfl⟩ | ⟨ca, hca, ua, hua, rfl⟩ | ⟨ca, hca, ua, hua, rfl⟩ <;>
    rcases hmem_I b hb with ⟨sb, hsb, rfl⟩ | ⟨sb, hsb, rfl⟩ | ⟨cb, hcb, ub, hub, rfl⟩ | ⟨cb, hcb, ub, hub, rfl⟩
    · exact hadj
    · rcases hadj with hne | hconf
      · exact hne ((hC_mode sa hsa).trans (hC_mode sb hsb).symm)
      · exact hC_noconf sa hsa sb hsb hconf
    · exact hadj
    · have hma : cfg.selMode sa = m₀ := hC_mode sa hsa
      rcases hadj with h1 | ⟨c', hc's, hc'eq⟩
      · exact h1 cb (hma.symm ▸ rfl)
      · rw [hma] at hc'eq
        exact (Finset.mem_sdiff.mp hcb).2 (Finset.mem_biUnion.mpr ⟨sa, hsa, (cfg.negGrp_inj m₀ hc'eq) ▸ hc's⟩)
    · rcases hadj with hne | hconf
      · exact hne ((hC_mode sb hsb).trans (hC_mode sa hsa).symm)
      · exact hC_noconf sb hsb sa hsa hconf
    · exact hadj
    · have hma : cfg.selMode sa = m₀ := hC_mode sa hsa
      rcases hadj with h1 | ⟨c', hc's, hc'eq⟩
      · exact h1 cb (hma.symm ▸ rfl)
      · rw [hma] at hc'eq
        exact (Finset.mem_sdiff.mp hcb).2 (Finset.mem_biUnion.mpr ⟨sa, hsa, (cfg.posGrp_inj m₀ hc'eq) ▸ hc's⟩)
    · exact hadj
    · exact hadj
    · have hmb : cfg.selMode sb = m₀ := hC_mode sb hsb
      rcases hadj with h1 | ⟨c', hc's, hc'eq⟩
      · exact h1 ca (hmb.symm ▸ rfl)
      · rw [hmb] at hc'eq
        exact (Finset.mem_sdiff.mp hca).2 (Finset.mem_biUnion.mpr ⟨sb, hsb, (cfg.posGrp_inj m₀ hc'eq) ▸ hc's⟩)
    · exact hadj
    · by_cases hcc : ca = cb
      · subst hcc; exact (hW_max ca (Finset.mem_sdiff.mp hca).2).1 hua hub (by simp) hadj
      · exact cfg.induced_mode m₀ ca cb ua ub hcc hadj
    · have hmb : cfg.selMode sb = m₀ := hC_mode sb hsb
      rcases hadj with h1 | ⟨c', hc's, hc'eq⟩
      · exact h1 ca (hmb.symm ▸ rfl)
      · rw [hmb] at hc'eq
        exact (Finset.mem_sdiff.mp hca).2 (Finset.mem_biUnion.mpr ⟨sb, hsb, (cfg.negGrp_inj m₀ hc'eq) ▸ hc's⟩)
    · exact hadj
    · by_cases hcc : cb = ca
      · subst hcc; exact (hW_max cb (Finset.mem_sdiff.mp hcb).2).1 hub hua (by simp) hadj
      · exact cfg.induced_mode m₀ cb ca ub ua hcc hadj
    · exact hadj
  obtain ⟨s₀, hs₀⟩ := hC_ne
  have hs₀_pos : Sum.inl (Sum.inr (Sum.inl s₀)) ∈ I :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs₀))
  have hs₀_neg : Sum.inr (Sum.inr (Sum.inl s₀)) ∈ I :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs₀))
  have hMax : Maximal (fun t : Finset _ => (commonGraph cfg).IsIndepSet (t : Set _)) I := by
    refine ⟨hIndep, ?_⟩
    intro t ht hIt v hv; by_contra hvI
    rcases v with (p | (s | g)) | (q | (s | g))
    · by_cases hact : ∃ c : Fin D, p.1 = cfg.posGrp m₀ c
      · obtain ⟨c, hc⟩ := hact
        by_cases hcov : c ∈ Covered
        · obtain ⟨sc, hsc, hc_sc⟩ := Finset.mem_biUnion.mp hcov
          have hmem : Sum.inr (Sum.inr (Sum.inl sc)) ∈ t :=
            hIt (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsc)))
          exact ht hv hmem (by simp) (Or.inr ⟨c, hc_sc, (hC_mode sc hsc).symm ▸ hc⟩)
        · have hp_notW : Sum.inl p.2 ∉ W c := fun hmemW => hvI (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcov⟩,
              Finset.mem_image.mpr ⟨Sum.inl p.2, hmemW, congrArg Sum.inl (congrArg Sum.inl (Prod.ext hc.symm rfl))⟩⟩))
          have hne_indep : ¬ (cellGraph cfg m₀ c).IsIndepSet ((insert (Sum.inl p.2) (W c) : Finset _) : Set _) :=
            fun hins => hp_notW ((hW_max c hcov).2 hins (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
          have hex_u : ∃ u : Fin U, Sum.inr u ∈ W c ∧ cfg.edgeAdj (cfg.posGrp m₀ c, p.2) (cfg.negGrp m₀ c, u) := by
            by_contra hall; push Not at hall; apply hne_indep
            intro x hx y hy hxy hadj; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact hxy rfl
            · cases y with | inl _ => exact hadj | inr u => exact hall u hy hadj
            · cases x with | inl _ => exact hadj | inr u => exact hall u hx hadj
            · exact (hW_max c hcov).1 hx hy hxy hadj
          obtain ⟨u, huW, hadj_u⟩ := hex_u
          have hmem : Sum.inr (Sum.inl (cfg.negGrp m₀ c, u)) ∈ t :=
            hIt (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcov⟩, Finset.mem_image.mpr ⟨Sum.inr u, huW, rfl⟩⟩))
          have hpeq : p = (cfg.posGrp m₀ c, p.2) := Prod.ext hc rfl
          rw [hpeq] at hv; exact ht hv hmem (by simp) hadj_u
      · push Not at hact
        exact ht hv (hIt hs₀_neg) (by simp) (Or.inl (fun c => (hC_mode s₀ hs₀).symm ▸ hact c))
    · by_cases hsm : cfg.selMode s = m₀
      · have hs_notC : s ∉ C := fun hsC =>
          hvI (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hsC)))
        rcases hdom_sel s hsm hs_notC with ⟨s', hs', hconf, _⟩ | ⟨c, hcs, hcov⟩
        · exact ht hv (hIt (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs'))))
            (by simp) (Or.inr hconf)
        · obtain ⟨_, ⟨u, huW⟩⟩ := hW_both c hcov
          exact ht hv (hIt (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcov⟩, Finset.mem_image.mpr ⟨Sum.inr u, huW, rfl⟩⟩)))
            (by simp) (Or.inr ⟨c, hcs, hsm.symm ▸ rfl⟩)
      · exact ht hv (hIt hs₀_neg) (by simp) (Or.inl (fun h => hsm (h.trans (hC_mode s₀ hs₀))))
    · exact ht hv (hIt hs₀_neg) (by simp) trivial
    · by_cases hact : ∃ c : Fin D, q.1 = cfg.negGrp m₀ c
      · obtain ⟨c, hc⟩ := hact
        by_cases hcov : c ∈ Covered
        · obtain ⟨sc, hsc, hc_sc⟩ := Finset.mem_biUnion.mp hcov
          exact ht hv (hIt (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hsc))))
            (by simp) (Or.inr ⟨c, hc_sc, (hC_mode sc hsc).symm ▸ hc⟩)
        · have hq_notW : Sum.inr q.2 ∉ W c := fun hmemW => hvI (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcov⟩,
              Finset.mem_image.mpr ⟨Sum.inr q.2, hmemW, congrArg Sum.inr (congrArg Sum.inl (Prod.ext hc.symm rfl))⟩⟩))
          have hne_indep : ¬ (cellGraph cfg m₀ c).IsIndepSet ((insert (Sum.inr q.2) (W c) : Finset _) : Set _) :=
            fun hins => hq_notW ((hW_max c hcov).2 hins (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
          have hex_u : ∃ u : Fin U, Sum.inl u ∈ W c ∧ cfg.edgeAdj (cfg.posGrp m₀ c, u) (cfg.negGrp m₀ c, q.2) := by
            by_contra hall; push Not at hall; apply hne_indep
            intro x hx y hy hxy hadj; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact hxy rfl
            · cases y with | inl u => exact hall u hy hadj | inr _ => exact hadj
            · cases x with | inl u => exact hall u hx hadj | inr _ => exact hadj
            · exact (hW_max c hcov).1 hx hy hxy hadj
          obtain ⟨u, huW, hadj_u⟩ := hex_u
          have hmem : Sum.inl (Sum.inl (cfg.posGrp m₀ c, u)) ∈ t :=
            hIt (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcov⟩, Finset.mem_image.mpr ⟨Sum.inl u, huW, rfl⟩⟩))
          have hqeq : q = (cfg.negGrp m₀ c, q.2) := Prod.ext hc rfl
          rw [hqeq] at hv; exact ht hv hmem (by simp) hadj_u
      · push Not at hact
        exact ht hv (hIt hs₀_pos) (by simp) (Or.inl (fun c => (hC_mode s₀ hs₀).symm ▸ hact c))
    · by_cases hsm : cfg.selMode s = m₀
      · have hs_notC : s ∉ C := fun hsC =>
          hvI (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsC)))
        rcases hdom_sel s hsm hs_notC with ⟨s', hs', _, hconf⟩ | ⟨c, hcs, hcov⟩
        · exact ht hv (hIt (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs'))))
            (by simp) (Or.inr hconf)
        · obtain ⟨⟨u, huW⟩, _⟩ := hW_both c hcov
          exact ht hv (hIt (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcov⟩, Finset.mem_image.mpr ⟨Sum.inl u, huW, rfl⟩⟩)))
            (by simp) (Or.inr ⟨c, hcs, hsm.symm ▸ rfl⟩)
      · exact ht hv (hIt hs₀_pos) (by simp) (Or.inl (fun h => hsm ((hC_mode s₀ hs₀).symm.trans h).symm))
    · exact ht hv (hIt hs₀_pos) (by simp) trivial
  refine ⟨I, hMax, ?_, ⟨_, hs₀_pos⟩, ⟨_, hs₀_neg⟩⟩
  intro v hv
  rcases hmem_I v hv with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨c, hc, u, hu, rfl⟩ | ⟨c, hc, u, hu, rfl⟩
  · exact (hC_unmarked s hs).1
  · exact (hC_unmarked s hs).2
  · exact (hW_unmarked c (Finset.mem_sdiff.mp hc).2).1 u hu
  · exact (hW_unmarked c (Finset.mem_sdiff.mp hc).2).2 u hu

/-! ## Section 7: Bernoulli Marginalization, Nested-Block System, and Lemma 4 -/

def bernBool (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma bernBool_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bernBool p b := by
  cases b <;> simp [bernBool] <;> linarith

lemma bernBool_sum (p : ℝ) : ∑ b : Bool, bernBool p b = 1 := by
  simp [bernBool]

lemma bernoulliWeight_eq_prod_bernBool {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (S : Finset α) :
    bernoulliWeight p S = ∏ a : α, bernBool p (decide (a ∈ S)) := by
  unfold bernoulliWeight
  have h1 : ∏ a : α, bernBool p (decide (a ∈ S)) =
      (∏ a ∈ S, bernBool p (decide (a ∈ S))) * (∏ a ∈ Finset.univ \ S, bernBool p (decide (a ∈ S))) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    have hun : S ∪ (Finset.univ \ S) = Finset.univ := by ext a; simp
    rw [hun]
  rw [h1]
  have hL : ∏ a ∈ S, bernBool p (decide (a ∈ S)) = p ^ S.card := by
    calc ∏ a ∈ S, bernBool p (decide (a ∈ S)) = ∏ _a ∈ S, p :=
          Finset.prod_congr rfl fun a ha => by simp [bernBool, ha]
      _ = p ^ S.card := Finset.prod_const p
  have hR : ∏ a ∈ Finset.univ \ S, bernBool p (decide (a ∈ S)) = (1 - p) ^ (Fintype.card α - S.card) := by
    calc ∏ a ∈ Finset.univ \ S, bernBool p (decide (a ∈ S)) = ∏ _a ∈ Finset.univ \ S, (1 - p) :=
          Finset.prod_congr rfl fun a ha => by
            have hnot : a ∉ S := (Finset.mem_sdiff.mp ha).2
            simp [bernBool, hnot]
      _ = (1 - p) ^ (Finset.univ \ S).card := Finset.prod_const (1 - p)
      _ = (1 - p) ^ (Fintype.card α - S.card) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [hL, hR]

/-- Marginalization of `bernoulliWeight p` onto any injected subset `ι : I ↪ α`. -/
lemma bernoulli_marginal_prod_eq {α I : Type*} [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    (p : ℝ) (ι : I ↪ α) (F : (I → Bool) → ℝ) :
    ∑ S : Finset α, bernoulliWeight p S * F (fun i => decide (ι i ∈ S)) =
      ∑ f : I → Bool, (∏ i : I, bernBool p (f i)) * F f := by
  classical
  let e1 : Finset α ≃ (α → Bool) :=
    { toFun := fun S a => decide (a ∈ S)
      invFun := fun g => Finset.univ.filter (fun a => g a = true)
      left_inv := fun S => by ext a; simp
      right_inv := fun g => by funext a; cases h : g a <;> simp [h] }
  have hstep1 : ∑ S : Finset α, bernoulliWeight p S * F (fun i => decide (ι i ∈ S)) =
      ∑ g : α → Bool, (∏ a : α, bernBool p (g a)) * F (fun i => g (ι i)) := by
    refine Fintype.sum_equiv e1 _ _ fun S => ?_
    simp [e1, bernoulliWeight_eq_prod_bernBool]
  rw [hstep1]
  let Im : Finset α := Finset.univ.image ι
  let Rest := {a : α // a ∉ Im}
  let e2 : (α → Bool) ≃ ((I → Bool) × (Rest → Bool)) :=
    { toFun := fun g => (fun i => g (ι i), fun r => g r.1)
      invFun := fun fg a =>
        if h : a ∈ Im then fg.1 (Classical.choose (Finset.mem_image.mp h))
        else fg.2 ⟨a, h⟩
      left_inv := fun g => by
        funext a; dsimp only; split_ifs with h
        · have hc := (Classical.choose_spec (Finset.mem_image.mp h)).2
          rw [hc]
        · rfl
      right_inv := fun ⟨f, r⟩ => by
        refine Prod.ext ?_ ?_
        · funext i; dsimp only
          have hi : ι i ∈ Im := Finset.mem_image_of_mem ι (Finset.mem_univ i)
          simp only [hi, ↓reduceDIte]
          have hc := (Classical.choose_spec (Finset.mem_image.mp hi)).2
          rw [ι.injective hc]
        · funext ⟨a, ha⟩; dsimp only; simp only [ha, ↓reduceDIte] }
  have hprod_split : ∀ g : α → Bool,
      ∏ a : α, bernBool p (g a) =
        (∏ i : I, bernBool p (g (ι i))) * (∏ r : Rest, bernBool p (g r.1)) := by
    intro g
    have hun : Im ∪ (Finset.univ \ Im) = Finset.univ := by ext a; simp
    rw [← Finset.prod_subset (Finset.subset_univ (Im ∪ (Finset.univ \ Im))) (by intro a _ ha; exact (ha (hun.symm ▸ Finset.mem_univ a)).elim),
        Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    · rw [Finset.prod_image (fun i₁ _ i₂ _ h => ι.injective h)]
    · refine Finset.prod_bij (fun a ha => (⟨a, (Finset.mem_sdiff.mp ha).2⟩ : Rest)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨a, ha⟩ _; exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩, rfl⟩
      · intro _ _; rfl
  have hstep2 : ∑ g : α → Bool, (∏ a : α, bernBool p (g a)) * F (fun i => g (ι i)) =
      ∑ fg : (I → Bool) × (Rest → Bool),
        ((∏ i : I, bernBool p (fg.1 i)) * (∏ r : Rest, bernBool p (fg.2 r))) * F fg.1 := by
    refine Fintype.sum_equiv e2 _ _ fun g => ?_
    simp only [e2, Equiv.coe_fn_mk, hprod_split g]
  rw [hstep2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hrest_sum : ∑ r : Rest → Bool, ∏ x : Rest, bernBool p (r x) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => by simp [bernBool]
  calc ∑ r : Rest → Bool, ((∏ i : I, bernBool p (f i)) * (∏ x : Rest, bernBool p (r x))) * F f
      = ((∏ i : I, bernBool p (f i)) * F f) * ∑ r : Rest → Bool, ∏ x : Rest, bernBool p (r x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    _ = (∏ i : I, bernBool p (f i)) * F f := by rw [hrest_sum, mul_one]

/-- Pair of independent Bernoulli subsets on `α` equals a single Bernoulli subset on `α ⊕ α`. -/
lemma bernoulli_pair_eq_sum_type {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (F : Finset α → Finset α → ℝ) :
    ∑ S₁ : Finset α, ∑ S₂ : Finset α, bernoulliWeight p S₁ * bernoulliWeight p S₂ * F S₁ S₂ =
      ∑ S : Finset (α ⊕ α), bernoulliWeight p S *
        F (Finset.univ.filter (fun a => Sum.inl a ∈ S)) (Finset.univ.filter (fun a => Sum.inr a ∈ S)) := by
  classical
  let e : (Finset α × Finset α) ≃ Finset (α ⊕ α) :=
    { toFun := fun P => P.1.image Sum.inl ∪ P.2.image Sum.inr
      invFun := fun S => (Finset.univ.filter (fun a => Sum.inl a ∈ S),
                          Finset.univ.filter (fun a => Sum.inr a ∈ S))
      left_inv := fun ⟨S₁, S₂⟩ => by
        refine Prod.ext (by ext a; simp) (by ext a; simp)
      right_inv := fun S => by
        ext x; cases x with
        | inl a => simp
        | inr a => simp }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨S₁, S₂⟩ => ?_
  have hL : Finset.univ.filter (fun a : α => Sum.inl a ∈ e (S₁, S₂)) = S₁ := by ext a; simp [e]
  have hR : Finset.univ.filter (fun a : α => Sum.inr a ∈ e (S₁, S₂)) = S₂ := by ext a; simp [e]
  rw [hL, hR]
  congr 1
  rw [bernoulliWeight_eq_prod_bernBool, bernoulliWeight_eq_prod_bernBool,
      bernoulliWeight_eq_prod_bernBool, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => by simp [e]
  · refine Finset.prod_congr rfl fun a _ => by simp [e]

/-- Two-level independent product tail bound: if each group `i : I₁` has `I₂` independent trials
each bad with probability `≤ q`, and group `i` is bad if `≥ k₂` trials are bad, then the probability
that `≥ k₁` groups are bad is at most `C(|I₁|, k₁) * (C(|I₂|, k₂) * q^k₂)^k₁`. -/
lemma indep_prod_two_level_bad_count_le
    {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {Ω : I₁ → I₂ → Type*} [∀ i j, Fintype (Ω i j)]
    (w : ∀ i j, Ω i j → ℝ)
    (hw_nn : ∀ i j x, 0 ≤ w i j x) (hw_sum : ∀ i j, ∑ x : Ω i j, w i j x = 1)
    (Bad : ∀ i j, Ω i j → Prop) [∀ i j, DecidablePred (Bad i j)]
    {q : ℝ} (hq_nn : 0 ≤ q)
    (hbad_le : ∀ i j, ∑ x ∈ Finset.univ.filter (Bad i j), w i j x ≤ q)
    (k₁ k₂ : ℕ) :
    let GroupBad (i : I₁) (g : ∀ j : I₂, Ω i j) : Prop :=
      k₂ ≤ (Finset.univ.filter (fun j : I₂ => Bad i j (g j))).card
    ∑ f ∈ Finset.univ.filter (fun f : ∀ i j, Ω i j =>
        k₁ ≤ (Finset.univ.filter (fun i : I₁ => GroupBad i (f i))).card),
      (∏ i : I₁, ∏ j : I₂, w i j (f i j)) ≤
      (Nat.choose (Fintype.card I₁) k₁ : ℝ) *
        ((Nat.choose (Fintype.card I₂) k₂ : ℝ) * q ^ k₂) ^ k₁ := by
  classical
  dsimp only
  let W (i : I₁) (g : ∀ j : I₂, Ω i j) : ℝ := ∏ j : I₂, w i j (g j)
  have hW_nn : ∀ i g, 0 ≤ W i g := fun i g => Finset.prod_nonneg fun j _ => hw_nn i j (g j)
  have hW_sum : ∀ i, ∑ g : ∀ j : I₂, Ω i j, W i g = 1 := fun i => by
    dsimp [W]; rw [← Fintype.prod_sum]; simp [hw_sum i]
  have hq2_nn : 0 ≤ (Nat.choose (Fintype.card I₂) k₂ : ℝ) * q ^ k₂ := by positivity
  have hGrp_le : ∀ i : I₁,
      ∑ g ∈ Finset.univ.filter (fun g : ∀ j : I₂, Ω i j =>
          k₂ ≤ (Finset.univ.filter (fun j : I₂ => Bad i j (g j))).card), W i g ≤
        (Nat.choose (Fintype.card I₂) k₂ : ℝ) * q ^ k₂ := fun i =>
    indep_prod_bad_count_le (w i) (hw_nn i) (hw_sum i) (Bad i) hq_nn (hbad_le i) k₂
  exact indep_prod_bad_count_le W hW_nn hW_sum
    (fun i g => k₂ ≤ (Finset.univ.filter (fun j : I₂ => Bad i j (g j))).card)
    hq2_nn hGrp_le k₁

/-- Parameters of the nested-block system for `D = 2^L`. -/
def blockA (j : ℕ) : ℕ := 64 * (j + 1) ^ 2
def blockD (j : ℕ) : ℕ := 2 ^ (24 + j)
def blockM (L j : ℕ) : ℕ := 2 ^ L / (blockA j * blockD j)
def blockQ (L j : ℕ) : ℕ := 2 ^ L / blockD j
def blockR (j : ℕ) : ℕ := 4 * (blockD j / (4 * blockA j))

lemma blockM_zero_at_L (L : ℕ) : blockM L L = 0 := by
  unfold blockM blockA blockD
  refine Nat.div_eq_of_lt ?_
  have h1 : 2 ^ L < 2 ^ (24 + L) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : 0 < 64 * (L + 1) ^ 2 := by positivity
  exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ h2)

lemma blockM_pos_zero {L : ℕ} (hL : 40 ≤ L) : 1 ≤ blockM L 0 := by
  unfold blockM blockA blockD
  have h1 : 64 * (0 + 1) ^ 2 * 2 ^ (24 + 0) = 2 ^ 30 := by norm_num
  rw [h1]
  have h2 : 2 ^ 30 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.div_pos h2 (by positivity)

lemma blockM_anti (L : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : blockM L j₂ ≤ blockM L j₁ := by
  unfold blockM blockA blockD
  refine Nat.div_le_div_left ?_ (by positivity)
  have hA : 64 * (j₁ + 1) ^ 2 ≤ 64 * (j₂ + 1) ^ 2 := by nlinarith
  have hD : 2 ^ (24 + j₁) ≤ 2 ^ (24 + j₂) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul hA hD

/-- Top active level `J` for `D = 2^L`: the largest `j` with `1 ≤ blockM L j`. -/
noncomputable def blockMaxLevel (L : ℕ) : ℕ :=
  Nat.find (⟨L, blockM_zero_at_L L⟩ : ∃ j, blockM L j = 0) - 1

lemma blockMaxLevel_props {L : ℕ} (hL : 40 ≤ L) :
    (∀ j ≤ blockMaxLevel L, 1 ≤ blockM L j) ∧
    blockM L (blockMaxLevel L + 1) = 0 ∧
    blockMaxLevel L + 1 ≤ L := by
  classical
  set k := Nat.find (⟨L, blockM_zero_at_L L⟩ : ∃ j, blockM L j = 0)
  have hk_spec : blockM L k = 0 := Nat.find_spec (⟨L, blockM_zero_at_L L⟩ : ∃ j, blockM L j = 0)
  have hk_le : k ≤ L := Nat.find_min' _ (blockM_zero_at_L L)
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_spec
    have := blockM_pos_zero hL
    omega
  have hJ : blockMaxLevel L + 1 = k := by
    change k - 1 + 1 = k; omega
  refine ⟨?_, by rw [hJ]; exact hk_spec, by omega⟩
  intro j hj
  have hlt : j < k := by change j ≤ k - 1 at hj; omega
  have hne : blockM L j ≠ 0 := Nat.find_min (⟨L, blockM_zero_at_L L⟩ : ∃ j, blockM L j = 0) hlt
  omega

/-- Elementary arithmetic bounds for `blockA, blockD, blockR` holding for ALL `j : ℕ`. -/
lemma block_arith_bounds (j : ℕ) :
    Even (blockR j) ∧
    512 ≤ blockR j ∧
    blockD j / (2 * blockA j) ≤ blockR j ∧
    blockA j ≤ 16 * (blockR j) ^ 2 ∧
    blockR j ≤ blockD j / blockA j := by
  have hpow_ge : ∀ n : ℕ, 16384 * (n + 1) ^ 2 ≤ 2 ^ (24 + n) := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rcases lt_or_ge m 3 with hm | hm
      · interval_cases m <;> norm_num
      · have hsq : (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
        have hpow : 2 ^ (24 + (m + 1)) = 2 * 2 ^ (24 + m) := by
          rw [show 24 + (m + 1) = (24 + m) + 1 by omega, pow_succ, mul_comm]
        nlinarith
  have hpow_cube : ∀ n : ℕ, (n + 1) ^ 3 ≤ 2 ^ (16 + n) := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rcases lt_or_ge m 4 with hm | hm
      · interval_cases m <;> norm_num
      · have hcb : (m + 2) ^ 3 ≤ 2 * (m + 1) ^ 3 := by
          have h0 : 8 ≤ m ^ 2 := by nlinarith
          have h1 : m * 8 ≤ m * m ^ 2 := Nat.mul_le_mul_left m h0
          have h2 : (m + 2) ^ 3 = m * m ^ 2 + 6 * m ^ 2 + 12 * m + 8 := by ring
          have h3 : 2 * (m + 1) ^ 3 = 2 * (m * m ^ 2) + 6 * m ^ 2 + 6 * m + 2 := by ring
          omega
        have hpow : 2 ^ (16 + (m + 1)) = 2 * 2 ^ (16 + m) := by
          rw [show 16 + (m + 1) = (16 + m) + 1 by omega, pow_succ, mul_comm]
        nlinarith
  have hq4_ge : 64 ≤ blockD j / (4 * blockA j) := by
    unfold blockD blockA
    have := hpow_ge j
    exact Nat.le_div_iff_mul_le (by positivity) |>.mpr (by nlinarith)
  -- Stronger lower bound: `blockD j / (4 * blockA j) ≥ 128` for `512 ≤ blockR j`
  have hpow_ge2 : ∀ n : ℕ, 32768 * (n + 1) ^ 2 ≤ 2 ^ (24 + n) := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rcases lt_or_ge m 3 with hm | hm
      · interval_cases m <;> norm_num
      · have hsq : (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
        have hpow : 2 ^ (24 + (m + 1)) = 2 * 2 ^ (24 + m) := by
          rw [show 24 + (m + 1) = (24 + m) + 1 by omega, pow_succ, mul_comm]
        nlinarith
  have hq4_ge128 : 128 ≤ blockD j / (4 * blockA j) := by
    unfold blockD blockA
    have := hpow_ge2 j
    exact Nat.le_div_iff_mul_le (by positivity) |>.mpr (by nlinarith)
  have hEven : Even (blockR j) := ⟨2 * (blockD j / (4 * blockA j)), by unfold blockR; ring⟩
  have h512 : 512 ≤ blockR j := by unfold blockR; omega
  have hR_ge : blockD j / (2 * blockA j) ≤ blockR j := by
    unfold blockR
    have hdiv : blockD j / (2 * blockA j) ≤ 2 * (blockD j / (4 * blockA j)) + 1 := by
      have hApos : 0 < blockA j := by unfold blockA; positivity
      have h4A : blockD j / (4 * blockA j) = (blockD j / (2 * blockA j)) / 2 := by
        rw [show 4 * blockA j = (2 * blockA j) * 2 by ring, ← Nat.div_div_eq_div_mul]
      omega
    omega
  have hA_le_R2 : blockA j ≤ 16 * (blockR j) ^ 2 := by
    have h1 : (j + 1) ^ 3 ≤ 2 ^ (16 + j) := hpow_cube j
    have h2 : 4 * blockA j * (j + 1) ≤ blockD j * 4 := by
      unfold blockA blockD
      have hpow : 2 ^ (24 + j) = 256 * 2 ^ (16 + j) := by
        rw [show 24 + j = 8 + (16 + j) by omega, pow_add]; norm_num
      nlinarith
    have h3 : 2 * (j + 1) ≤ blockR j := by
      unfold blockR
      have hApos : 0 < 4 * blockA j := by unfold blockA; positivity
      have hdiv : (j + 1) / 4 ≤ blockD j / (4 * blockA j) := by
        refine (Nat.le_div_iff_mul_le hApos).mpr ?_
        have h4 : (j + 1) / 4 * 4 ≤ j + 1 := Nat.div_mul_le_self (j + 1) 4
        have : (j + 1) * (4 * blockA j) ≤ 4 * blockD j := by linarith
        nlinarith
      -- Actually `blockD j / (4 * blockA j) ≥ (j + 1)` directly because `2^(24+j) ≥ 256 * (j+1)^3`!
      have hdiv2 : j + 1 ≤ blockD j / (4 * blockA j) := by
        refine (Nat.le_div_iff_mul_le hApos).mpr ?_
        unfold blockA blockD
        have hpow : 2 ^ (24 + j) = 256 * 2 ^ (16 + j) := by
          rw [show 24 + j = 8 + (16 + j) by omega, pow_add]; norm_num
        nlinarith
      omega
    unfold blockA; nlinarith
  have hR_le : blockR j ≤ blockD j / blockA j := by
    unfold blockR
    have hApos : 0 < blockA j := by unfold blockA; positivity
    refine (Nat.le_div_iff_mul_le hApos).mpr ?_
    have := Nat.div_mul_le_self (blockD j) (4 * blockA j)
    linarith
  exact ⟨hEven, h512, hR_ge, hA_le_R2, hR_le⟩

lemma blockQ_mul_blockD {L j : ℕ} (hj : j ≤ blockMaxLevel L) (hL : 40 ≤ L) :
    24 + j ≤ L ∧ blockQ L j * blockD j = 2 ^ L ∧ blockQ L j ≤ 2 * blockA j * blockM L j := by
  have hm := (blockMaxLevel_props hL).1 j hj
  have hAd_le : blockA j * blockD j ≤ 2 ^ L := by
    by_contra hlt; push Not at hlt
    have := Nat.div_eq_of_lt hlt
    unfold blockM at hm; omega
  have h24 : 24 + j ≤ L := by
    have hd_le : 2 ^ (24 + j) ≤ 2 ^ L := by
      have hA1 : 0 < blockA j := by unfold blockA; positivity
      exact le_trans (Nat.le_mul_of_pos_left _ hA1) hAd_le
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hd_le
  have hdvd : blockD j ∣ 2 ^ L := by
    unfold blockD; exact Nat.pow_dvd_pow 2 h24
  have hqmul : blockQ L j * blockD j = 2 ^ L := Nat.div_mul_cancel hdvd
  have hm_eq : blockM L j = blockQ L j / blockA j := by
    unfold blockM blockQ
    rw [mul_comm, ← Nat.div_div_eq_div_mul]
  have hq_le : blockQ L j ≤ 2 * blockA j * blockM L j := by
    have hdiv := Nat.div_add_mod (blockQ L j) (blockA j)
    have hApos : 0 < blockA j := by unfold blockA; positivity
    have hmod := Nat.mod_lt (blockQ L j) hApos
    rw [← hm_eq] at hdiv
    nlinarith
  exact ⟨h24, hqmul, hq_le⟩

/-- The dyadic block of index `k : Fin (blockQ L j)` at level `j` inside `Fin (2^L)`. -/
def blockCells (L j : ℕ) (k : Fin (blockQ L j)) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter (fun c : Fin (2 ^ L) => c.val / blockD j = k.val)

lemma blockCells_card {L j : ℕ} (hL : 40 ≤ L) (hj : j ≤ blockMaxLevel L) (k : Fin (blockQ L j)) :
    (blockCells L j k).card = blockD j := by
  have ⟨_, hqmul, _⟩ := blockQ_mul_blockD hj hL
  have hd_pos : 0 < blockD j := by unfold blockD; positivity
  rw [← Fintype.card_fin (blockD j), ← Finset.card_univ]
  refine Finset.card_bij (fun c _ => (⟨c.val % blockD j, Nat.mod_lt _ hd_pos⟩ : Fin (blockD j))) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro c₁ hc₁ c₂ hc₂ heq
    have hq1 : c₁.val / blockD j = k.val := (Finset.mem_filter.mp hc₁).2
    have hq2 : c₂.val / blockD j = k.val := (Finset.mem_filter.mp hc₂).2
    have hr : c₁.val % blockD j = c₂.val % blockD j := congrArg Fin.val heq
    exact Fin.ext (by
      have h1 := Nat.div_add_mod c₁.val (blockD j)
      have h2 := Nat.div_add_mod c₂.val (blockD j)
      rw [hq1] at h1; rw [hq2] at h2; omega)
  · intro r _
    have hlt : k.val * blockD j + r.val < 2 ^ L := by
      have hk := k.isLt; have hr := r.isLt; nlinarith
    refine ⟨⟨k.val * blockD j + r.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only
      rw [mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt r.isLt, add_zero]
    · exact Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt])

lemma blockCells_nonempty {L j : ℕ} (hL : 40 ≤ L) (hj : j ≤ blockMaxLevel L) (k : Fin (blockQ L j)) :
    (blockCells L j k).Nonempty := by
  rw [← Finset.card_pos, blockCells_card hL hj k]; unfold blockD; positivity

/-- Dyadic nesting: if `j₁ ≤ j₂` and two blocks intersect, the lower-level block is a subset of the higher-level block. -/
lemma blockCells_subset_of_not_disjoint {L j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    {k₁ : Fin (blockQ L j₁)} {k₂ : Fin (blockQ L j₂)}
    (hnd : ¬ Disjoint (blockCells L j₁ k₁) (blockCells L j₂ k₂)) :
    blockCells L j₁ k₁ ⊆ blockCells L j₂ k₂ := by
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨c₀, hc01, hc02⟩ := hnd
  have h01 : c₀.val / blockD j₁ = k₁.val := (Finset.mem_filter.mp hc01).2
  have h02 : c₀.val / blockD j₂ = k₂.val := (Finset.mem_filter.mp hc02).2
  have hd_eq : blockD j₂ = blockD j₁ * 2 ^ (j₂ - j₁) := by
    unfold blockD; rw [← pow_add]; congr 1; omega
  intro c hc
  have hc1 : c.val / blockD j₁ = k₁.val := (Finset.mem_filter.mp hc).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
  rw [hd_eq, ← Nat.div_div_eq_div_mul, hc1, ← h01, Nat.div_div_eq_div_mul, ← hd_eq, h02]

/-- A token in the nested-block system for `D = 2^L`: `(level j, block k, slot t)`. -/
abbrev BlockToken (L : ℕ) :=
  Σ j : Fin (blockMaxLevel L + 1), Fin (blockQ L j.1) × Fin (blockR j.1)

lemma card_BlockToken_lt {L : ℕ} (hL : 40 ≤ L) :
    Fintype.card (BlockToken L) < 2 ^ L / 32 := by
  have hcard : Fintype.card (BlockToken L) =
      ∑ j : Fin (blockMaxLevel L + 1), blockQ L j.1 * blockR j.1 := by
    simp [BlockToken, Fintype.card_sigma, Fintype.card_prod]
  rw [hcard]
  have hle : ∑ j : Fin (blockMaxLevel L + 1), blockQ L j.1 * blockR j.1 ≤
      ∑ j ∈ Finset.range (blockMaxLevel L + 1), (2 ^ L / blockA j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => blockQ L j * blockR j)]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_le : j ≤ blockMaxLevel L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ⟨_, hqmul, _⟩ := blockQ_mul_blockD hj_le hL
    have hRle := (block_arith_bounds j).2.2.2.2
    have hApos : 0 < blockA j := by unfold blockA; positivity
    refine (Nat.le_div_iff_mul_le hApos).mpr ?_
    have h1 : blockR j * blockA j ≤ blockD j := (Nat.le_div_iff_mul_le hApos).mp hRle
    calc blockQ L j * blockR j * blockA j = blockQ L j * (blockR j * blockA j) := by ring
      _ ≤ blockQ L j * blockD j := Nat.mul_le_mul_left _ h1
      _ = 2 ^ L := hqmul
  have hR_bound : ((∑ j ∈ Finset.range (blockMaxLevel L + 1), (2 ^ L / blockA j) : ℕ) : ℝ) <
      (2 ^ L : ℝ) / 32 := by
    push_cast
    calc ∑ j ∈ Finset.range (blockMaxLevel L + 1), ((2 ^ L / blockA j : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.range (blockMaxLevel L + 1), (2 ^ L : ℝ) / (blockA j : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_div_le (m := 2 ^ L) (n := blockA j) (α := ℝ))
      _ = ((2 ^ L : ℝ) / 64) * ∑ j ∈ Finset.range (blockMaxLevel L + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          unfold blockA; push_cast; field_simp
      _ < ((2 ^ L : ℝ) / 64) * 2 := by
          exact mul_lt_mul_of_pos_left (section4_sum_inv_sq_lt_two _) (by positivity)
      _ = (2 ^ L : ℝ) / 32 := by ring
  have hnat_lt : ∑ j ∈ Finset.range (blockMaxLevel L + 1), (2 ^ L / blockA j) < 2 ^ L / 32 := by
    have hdvd : 32 ∣ 2 ^ L := by
      have : 2 ^ 5 ∣ 2 ^ L := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have hmul : (∑ j ∈ Finset.range (blockMaxLevel L + 1), (2 ^ L / blockA j) : ℕ) * 32 < 2 ^ L := by
      have : ((∑ j ∈ Finset.range (blockMaxLevel L + 1), (2 ^ L / blockA j) : ℕ) : ℝ) * 32 < (2 ^ L : ℝ) := by linarith
      exact_mod_cast this
    omega
  exact lt_of_le_of_lt hle hnat_lt

/-- Existence of a deterministic Lemma-3 box assignment for all active levels `j ≤ blockMaxLevel L`. -/
lemma blockSystem_box_exists {L : ℕ} (hL : 40 ≤ L) :
    ∃ box : ∀ j : Fin (blockMaxLevel L + 1), Fin (blockQ L j.1) → Fin (blockR j.1) → Fin (blockM L j.1),
      ∀ j : Fin (blockMaxLevel L + 1), ∀ U : Finset (Fin (blockM L j.1)),
        U.card ≤ blockM L j.1 / 64 →
        (Finset.univ.filter (fun b : Fin (blockQ L j.1) =>
          blockR j.1 / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR j.1) => box j b t ∈ U)).card)).card ≤
          64 * U.card / blockR j.1 := by
  have hex : ∀ j : Fin (blockMaxLevel L + 1),
      ∃ box : Fin (blockQ L j.1) → Fin (blockR j.1) → Fin (blockM L j.1),
        ∀ U : Finset (Fin (blockM L j.1)), U.card ≤ blockM L j.1 / 64 →
          (Finset.univ.filter (fun b : Fin (blockQ L j.1) =>
            blockR j.1 / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR j.1) => box b t ∈ U)).card)).card ≤
            64 * U.card / blockR j.1 := fun j => by
    have hj : j.1 ≤ blockMaxLevel L := Nat.lt_succ_iff.mp j.2
    have hm := (blockMaxLevel_props hL).1 j.1 hj
    have ⟨_, _, hqA⟩ := blockQ_mul_blockD hj hL
    have ⟨hEven, h512, _, hAr, _⟩ := block_arith_bounds j.1
    exact lemma3_exists_box_assignment hm h512 hEven hqA hAr
  exact ⟨fun j => Classical.choose (hex j), fun j => Classical.choose_spec (hex j)⟩

/-- Section 4 conflict relation on `BlockToken L × Fin h`: distinct copies conflict iff they share
the same `(level, box)` OR their blocks intersect. -/
def blockCopyConflict {L h : ℕ}
    (box : ∀ j : Fin (blockMaxLevel L + 1), Fin (blockQ L j.1) → Fin (blockR j.1) → Fin (blockM L j.1))
    (s₁ s₂ : BlockToken L × Fin h) : Prop :=
  s₁ ≠ s₂ ∧
  ((∃ heq : s₁.1.1 = s₂.1.1,
      box s₁.1.1 s₁.1.2.1 s₁.1.2.2 =
        (heq ▸ box s₂.1.1 s₂.1.2.1 s₂.1.2.2)) ∨
    ¬ Disjoint (blockCells L s₁.1.1.1 s₁.1.2.1) (blockCells L s₂.1.1.1 s₂.1.2.1))

lemma blockCopyConflict_symm {L h : ℕ}
    (box : ∀ j : Fin (blockMaxLevel L + 1), Fin (blockQ L j.1) → Fin (blockR j.1) → Fin (blockM L j.1))
    {s₁ s₂ : BlockToken L × Fin h} (hc : blockCopyConflict box s₁ s₂) :
    blockCopyConflict box s₂ s₁ := by
  rcases s₁ with ⟨⟨j₁, k₁, t₁⟩, c₁⟩
  rcases s₂ with ⟨⟨j₂, k₂, t₂⟩, c₂⟩
  refine ⟨hc.1.symm, ?_⟩
  rcases hc.2 with ⟨heq, hbox⟩ | hnd
  · left; dsimp only at heq hbox ⊢; subst heq; exact ⟨rfl, hbox.symm⟩
  · right; exact fun hd => hnd hd.symm

/-- Size criterion (6) for block selectors: any non-conflicting `Spos, Sneg` satisfy
`|(Spos.biUnion supp) ∩ (Sneg.biUnion supp)| < 2^L / 32 ≤ 3 * 2^L / 4`. -/
theorem blockCopy_size_criterion {L h : ℕ} (hL : 40 ≤ L)
    (box : ∀ j : Fin (blockMaxLevel L + 1), Fin (blockQ L j.1) → Fin (blockR j.1) → Fin (blockM L j.1))
    (Spos Sneg : Finset (BlockToken L × Fin h))
    (hnc : ∀ s₁ ∈ Spos, ∀ s₂ ∈ Sneg, ¬ blockCopyConflict box s₁ s₂) :
    ((Spos.biUnion (fun s => blockCells L s.1.1.1 s.1.2.1)) ∩
     (Sneg.biUnion (fun s => blockCells L s.1.1.1 s.1.2.1))).card ≤ 3 * 2 ^ L / 4 := by
  classical
  let Both : Finset (BlockToken L × Fin h) := Spos ∩ Sneg
  -- Every point in the intersection belongs to some `s ∈ Both`.
  have hsub : (Spos.biUnion (fun s => blockCells L s.1.1.1 s.1.2.1)) ∩
      (Sneg.biUnion (fun s => blockCells L s.1.1.1 s.1.2.1)) ⊆
      Both.biUnion (fun s => blockCells L s.1.1.1 s.1.2.1) := by
    intro c hc
    obtain ⟨hcP, hcN⟩ := Finset.mem_inter.mp hc
    obtain ⟨s₁, hs1, hcs1⟩ := Finset.mem_biUnion.mp hcP
    obtain ⟨s₂, hs2, hcs2⟩ := Finset.mem_biUnion.mp hcN
    have hnd : ¬ Disjoint (blockCells L s₁.1.1.1 s₁.1.2.1) (blockCells L s₂.1.1.1 s₂.1.2.1) :=
      Finset.not_disjoint_iff.mpr ⟨c, hcs1, hcs2⟩
    have heq : s₁ = s₂ := by
      by_contra hne
      exact hnc s₁ hs1 s₂ hs2 ⟨hne, Or.inr hnd⟩
    subst heq
    exact Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_inter.mpr ⟨hs1, hs2⟩, hcs1⟩
  -- Distinct elements of `Both` at the same level `j` have distinct boxes, so at most `blockM L j` per level.
  have hlevel_card : ∀ j : Fin (blockMaxLevel L + 1),
      (Both.filter (fun s => s.1.1 = j)).card ≤ blockM L j.1 := by
    intro j
    have hinj : Set.InjOn (fun s : BlockToken L × Fin h =>
        if h : s.1.1 = j then h ▸ box s.1.1 s.1.2.1 s.1.2.2 else ⟨0, (blockMaxLevel_props hL).1 j.1 (Nat.lt_succ_iff.mp j.2)⟩)
        (Both.filter (fun s => s.1.1 = j) : Set _) := by
      intro s₁ hs1 s₂ hs2 hbox_eq
      dsimp only at hbox_eq
      have hj1 : s₁.1.1 = j := (Finset.mem_filter.mp hs1).2
      have hj2 : s₂.1.1 = j := (Finset.mem_filter.mp hs2).2
      simp only [hj1, hj2, ↓reduceDIte] at hbox_eq
      by_contra hne
      have hs1P : s₁ ∈ Spos := (Finset.mem_inter.mp (Finset.mem_filter.mp hs1).1).1
      have hs2N : s₂ ∈ Sneg := (Finset.mem_inter.mp (Finset.mem_filter.mp hs2).1).2
      refine hnc s₁ hs1P s₂ hs2N ⟨hne, Or.inl ⟨hj1.trans hj2.symm, ?_⟩⟩
      rcases s₁ with ⟨⟨j₁, k₁, t₁⟩, c₁⟩
      rcases s₂ with ⟨⟨j₂, k₂, t₂⟩, c₂⟩
      dsimp only at hj1 hj2 hbox_eq ⊢
      subst hj1; subst hj2; exact hbox_eq
    calc (Both.filter (fun s => s.1.1 = j)).card
        = ((Both.filter (fun s => s.1.1 = j)).image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (blockM L j.1))).card := Finset.card_le_univ _
      _ = blockM L j.1 := Fintype.card_fin _
  -- Sum block sizes over `Both`.
  have htotal : (Both.biUnion (fun s => blockCells L s.1.1.1 s.1.2.1)).card ≤
      ∑ j ∈ Finset.range (blockMaxLevel L + 1), blockM L j * blockD j := by
    calc (Both.biUnion (fun s => blockCells L s.1.1.1 s.1.2.1)).card
        ≤ ∑ s ∈ Both, (blockCells L s.1.1.1 s.1.2.1).card := Finset.card_biUnion_le
      _ = ∑ s ∈ Both, blockD s.1.1.1 := Finset.sum_congr rfl fun s _ =>
            blockCells_card hL (Nat.lt_succ_iff.mp s.1.1.2) s.1.2.1
      _ = ∑ j : Fin (blockMaxLevel L + 1), ∑ s ∈ Both.filter (fun s => s.1.1 = j), blockD s.1.1.1 := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : BlockToken L × Fin h => s.1.1)
              (fun _ _ => Finset.mem_univ _)]
      _ = ∑ j : Fin (blockMaxLevel L + 1), (Both.filter (fun s => s.1.1 = j)).card * blockD j.1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            calc ∑ s ∈ Both.filter (fun s => s.1.1 = j), blockD s.1.1.1
                = ∑ _s ∈ Both.filter (fun s => s.1.1 = j), blockD j.1 :=
                  Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
              _ = (Both.filter (fun s => s.1.1 = j)).card * blockD j.1 := by
                  rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j : Fin (blockMaxLevel L + 1), blockM L j.1 * blockD j.1 :=
            Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hlevel_card j)
      _ = ∑ j ∈ Finset.range (blockMaxLevel L + 1), blockM L j * blockD j :=
            Fin.sum_univ_eq_sum_range (fun j => blockM L j * blockD j) (blockMaxLevel L + 1)
  have hlt32 : ((∑ j ∈ Finset.range (blockMaxLevel L + 1), blockM L j * blockD j : ℕ) : ℝ) <
      (2 ^ L : ℝ) / 32 := by
    have hlt := section4_total_covered_lt_D_div_32 (D := (2 ^ L : ℝ)) (by positivity) (blockMaxLevel L + 1)
    have hle : ((∑ j ∈ Finset.range (blockMaxLevel L + 1), blockM L j * blockD j : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range (blockMaxLevel L + 1), (2 ^ L : ℝ) / (64 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
      push_cast
      refine Finset.sum_le_sum fun j _ => ?_
      have hmul : blockM L j * blockD j * blockA j ≤ 2 ^ L := by
        unfold blockM
        calc (2 ^ L / (blockA j * blockD j)) * blockD j * blockA j
            = (2 ^ L / (blockA j * blockD j)) * (blockA j * blockD j) := by ring
          _ ≤ 2 ^ L := Nat.div_mul_le_self _ _
      have hmulR : (blockM L j : ℝ) * (blockD j : ℝ) * (blockA j : ℝ) ≤ (2 ^ L : ℝ) := by exact_mod_cast hmul
      have hA_eq : (blockA j : ℝ) = 64 * ((j : ℝ) + 1) ^ 2 := by unfold blockA; push_cast; ring
      rw [← hA_eq, le_div_iff₀ (by unfold blockA; positivity)]
      exact hmulR
    exact lt_of_le_of_lt hle hlt
  have hnat32 : ∑ j ∈ Finset.range (blockMaxLevel L + 1), blockM L j * blockD j ≤ 3 * 2 ^ L / 4 := by
    have : ((∑ j ∈ Finset.range (blockMaxLevel L + 1), blockM L j * blockD j : ℕ) : ℝ) * 4 < (2 ^ L : ℝ) * 3 := by
      have : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
      linarith
    have h4 : (∑ j ∈ Finset.range (blockMaxLevel L + 1), blockM L j * blockD j) * 4 < 3 * 2 ^ L := by
      have : ((∑ j ∈ Finset.range (blockMaxLevel L + 1), blockM L j * blockD j) * 4 : ℕ) < 3 * 2 ^ L := by
        exact_mod_cast (by linarith : ((∑ j ∈ Finset.range (blockMaxLevel L + 1), blockM L j * blockD j : ℕ) : ℝ) * 4 < (3 * 2 ^ L : ℝ))
      exact this
    omega
  exact le_trans (Finset.card_le_card hsub) (le_trans htotal hnat32)

/-- Section 4 goodness condition (5) on token availability `avail`. -/
def blockSystemGood {L : ℕ}
    (avail : ∀ j : Fin (blockMaxLevel L + 1), Fin (blockQ L j.1) → Fin (blockR j.1) → Prop)
    [∀ j k, DecidablePred (avail j k)] : Prop :=
  (∀ j : Fin (blockMaxLevel L + 1), (hj : j.1 < blockMaxLevel L) →
    (Finset.univ.filter (fun k : Fin (blockQ L j.1) =>
      (Finset.univ.filter (fun t : Fin (blockR j.1) => avail j k t)).card < blockR j.1 / 2)).card ≤
      blockM L (j.1 + 1) / 64) ∧
  (∀ k : Fin (blockQ L (blockMaxLevel L)),
    blockR (blockMaxLevel L) / 2 ≤
      (Finset.univ.filter (fun t : Fin (blockR (blockMaxLevel L)) =>
        avail ⟨blockMaxLevel L, Nat.lt_succ_self _⟩ k t)).card)

/-- Section 4 deterministic covering theorem: under `blockSystemGood`, any nonempty request set `F`
of size `≤ blockM L 0 / 64` can be covered by a nonempty pairwise-nonconflicting collection `C` of
available tokens. -/
theorem blockSystem_cover {L : ℕ} (hL : 40 ≤ L)
    (box : ∀ j : Fin (blockMaxLevel L + 1), Fin (blockQ L j.1) → Fin (blockR j.1) → Fin (blockM L j.1))
    (hbox : ∀ j : Fin (blockMaxLevel L + 1), ∀ U : Finset (Fin (blockM L j.1)),
      U.card ≤ blockM L j.1 / 64 →
      (Finset.univ.filter (fun b : Fin (blockQ L j.1) =>
        blockR j.1 / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR j.1) => box j b t ∈ U)).card)).card ≤
        64 * U.card / blockR j.1)
    (avail : ∀ j : Fin (blockMaxLevel L + 1), Fin (blockQ L j.1) → Fin (blockR j.1) → Prop)
    [∀ j k, DecidablePred (avail j k)]
    (hgood : blockSystemGood avail)
    (F : Finset (Fin (2 ^ L))) (hF_ne : F.Nonempty) (hF_le : F.card ≤ blockM L 0 / 64) :
    ∃ C : Finset (BlockToken L), C.Nonempty ∧
      (∀ s ∈ C, avail s.1 s.2.1 s.2.2) ∧
      (∀ s₁ ∈ C, ∀ s₂ ∈ C, s₁ ≠ s₂ →
        Disjoint (blockCells L s₁.1.1 s₁.2.1) (blockCells L s₂.1.1 s₂.2.1) ∧
        (∀ heq : s₁.1 = s₂.1, box s₁.1 s₁.2.1 s₁.2.2 ≠ (heq ▸ box s₂.1 s₂.2.1 s₂.2.2))) ∧
      F ⊆ C.biUnion (fun s => blockCells L s.1.1 s.2.1) := by
  classical
  let J := blockMaxLevel L
  let isBad (j : Fin (J + 1)) (k : Fin (blockQ L j.1)) : Prop :=
    (Finset.univ.filter (fun t : Fin (blockR j.1) => avail j k t)).card < blockR j.1 / 2
  -- Helper: block index of `c : Fin (2^L)` at level `j`.
  let blkIdx (j : Fin (J + 1)) (c : Fin (2 ^ L)) : Fin (blockQ L j.1) :=
    ⟨c.val / blockD j.1, by
      have ⟨_, hqmul, _⟩ := blockQ_mul_blockD (Nat.lt_succ_iff.mp j.2) hL
      have hd_pos : 0 < blockD j.1 := by unfold blockD; positivity
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hqmul]; exact c.isLt)⟩
  have hmem_blkIdx : ∀ j c, c ∈ blockCells L j.1 (blkIdx j c) := fun j c =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩
  -- For each `c ∈ F`, climb to the first level `j ≤ J` where `blkIdx j c` is NOT bad.
  have hex_good_lvl : ∀ c : Fin (2 ^ L), ∃ j : ℕ, ∃ hj : j < J + 1, ¬ isBad ⟨j, hj⟩ (blkIdx ⟨j, hj⟩ c) := by
    intro c
    refine ⟨J, Nat.lt_succ_self J, ?_⟩
    dsimp only [isBad]; push Not; convert hgood.2 (blkIdx ⟨J, Nat.lt_succ_self J⟩ c)
  let climbLvl (c : Fin (2 ^ L)) : Fin (J + 1) :=
    ⟨Nat.find (hex_good_lvl c), (Nat.find_spec (hex_good_lvl c)).1⟩
  have hclimb_good : ∀ c, ¬ isBad (climbLvl c) (blkIdx (climbLvl c) c) := fun c =>
    (Nat.find_spec (hex_good_lvl c)).2
  have hclimb_prev_bad : ∀ c (hpos : 0 < (climbLvl c).1),
      isBad ⟨(climbLvl c).1 - 1, by omega⟩ (blkIdx ⟨(climbLvl c).1 - 1, by omega⟩ c) := by
    intro c hpos
    by_contra hnot
    have hlt : (climbLvl c).1 - 1 < Nat.find (hex_good_lvl c) := by dsimp [climbLvl] at hpos ⊢; omega
    exact Nat.find_min (hex_good_lvl c) hlt ⟨by omega, hnot⟩
  -- Candidate blocks `(j, k)` reached by `F`.
  let Cand : Finset (Σ j : Fin (J + 1), Fin (blockQ L j.1)) :=
    F.image (fun c => ⟨climbLvl c, blkIdx (climbLvl c) c⟩)
  -- Keep only maximal blocks (not strictly contained in another block of `Cand`).
  let MaxCand : Finset (Σ j : Fin (J + 1), Fin (blockQ L j.1)) :=
    Cand.filter (fun b => ∀ b' ∈ Cand, b'.1.1 > b.1.1 →
      Disjoint (blockCells L b.1.1 b.2) (blockCells L b'.1.1 b'.2))
  -- 1. Every `b ∈ Cand` is contained in some `b' ∈ MaxCand`.
  have hcover_cand : ∀ b ∈ Cand, ∃ b' ∈ MaxCand,
      blockCells L b.1.1 b.2 ⊆ blockCells L b'.1.1 b'.2 := by
    intro b hb
    -- Pick a block `b' ∈ Cand` intersecting `b` with maximum level `b'.1.1`.
    let Above := Cand.filter (fun b' => ¬ Disjoint (blockCells L b.1.1 b.2) (blockCells L b'.1.1 b'.2))
    have hA_ne : Above.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, by
      rw [Finset.not_disjoint_iff]
      obtain ⟨x, hx⟩ := blockCells_nonempty hL (Nat.lt_succ_iff.mp b.1.2) b.2
      exact ⟨x, hx, hx⟩⟩⟩
    obtain ⟨b', hb'A, hb'_max⟩ := Above.exists_max_image (fun x => x.1.1) hA_ne
    have hb'C : b' ∈ Cand := (Finset.mem_filter.mp hb'A).1
    have hb'_nd : ¬ Disjoint (blockCells L b.1.1 b.2) (blockCells L b'.1.1 b'.2) :=
      (Finset.mem_filter.mp hb'A).2
    have hbb'_lvl : b.1.1 ≤ b'.1.1 := hb'_max b (Finset.mem_filter.mpr ⟨hb, by
      rw [Finset.not_disjoint_iff]
      obtain ⟨x, hx⟩ := blockCells_nonempty hL (Nat.lt_succ_iff.mp b.1.2) b.2
      exact ⟨x, hx, hx⟩⟩)
    have hsub : blockCells L b.1.1 b.2 ⊆ blockCells L b'.1.1 b'.2 :=
      blockCells_subset_of_not_disjoint hbb'_lvl hb'_nd
    refine ⟨b', Finset.mem_filter.mpr ⟨hb'C, fun b'' hb''C hgt => ?_⟩, hsub⟩
    by_contra hnd''
    have hsub'' : blockCells L b'.1.1 b'.2 ⊆ blockCells L b''.1.1 b''.2 :=
      blockCells_subset_of_not_disjoint (le_of_lt hgt) hnd''
    have hb_nd'' : ¬ Disjoint (blockCells L b.1.1 b.2) (blockCells L b''.1.1 b''.2) := by
      rw [Finset.not_disjoint_iff]
      obtain ⟨x, hx⟩ := blockCells_nonempty hL (Nat.lt_succ_iff.mp b.1.2) b.2
      exact ⟨x, hx, hsub'' (hsub hx)⟩
    have hle := hb'_max b'' (Finset.mem_filter.mpr ⟨hb''C, hb_nd''⟩)
    omega
  -- 2. Distinct blocks in `MaxCand` are pairwise disjoint!
  have hMax_disj : ∀ b₁ ∈ MaxCand, ∀ b₂ ∈ MaxCand, b₁ ≠ b₂ →
      Disjoint (blockCells L b₁.1.1 b₁.2) (blockCells L b₂.1.1 b₂.2) := by
    intro b₁ hb1 b₂ hb2 hne
    rcases lt_trichotomy b₁.1.1 b₂.1.1 with hlt | heq | hgt
    · exact (Finset.mem_filter.mp hb1).2 b₂ (Finset.mem_filter.mp hb2).1 hlt
    · -- Same level, different block indices → disjoint by definition of `blockCells`!
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      have h1 : c.val / blockD b₁.1.1 = b₁.2.val := (Finset.mem_filter.mp hc1).2
      have h2 : c.val / blockD b₂.1.1 = b₂.2.val := (Finset.mem_filter.mp hc2).2
      apply hne
      rcases b₁ with ⟨⟨j₁, hj1⟩, k₁⟩
      rcases b₂ with ⟨⟨j₂, hj2⟩, k₂⟩
      dsimp only at heq h1 h2
      subst heq
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk; rfl
    · exact ((Finset.mem_filter.mp hb2).2 b₁ (Finset.mem_filter.mp hb1).1 hgt).symm
  -- 3. At each level `j`, the set `Lvl j := {k | ⟨j, k⟩ ∈ MaxCand}` has size `≤ blockM L j / 64`
  --    and every `k ∈ Lvl j` is NOT bad.
  let Lvl (j : Fin (J + 1)) : Finset (Fin (blockQ L j.1)) :=
    Finset.univ.filter (fun k => (⟨j, k⟩ : Σ j : Fin (J + 1), Fin (blockQ L j.1)) ∈ MaxCand)
  have hLvl_good : ∀ j k, k ∈ Lvl j → ¬ isBad j k := by
    intro j k hk
    have hC : (⟨j, k⟩ : Σ j : Fin (J + 1), Fin (blockQ L j.1)) ∈ Cand :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).1
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hC
    have hgood_c := hclimb_good c
    cases hc; exact hgood_c
  have hLvl_card : ∀ j : Fin (J + 1), (Lvl j).card ≤ blockM L j.1 / 64 := by
    intro j
    by_cases hj0 : j.1 = 0
    · -- Level 0: each `k ∈ Lvl j` comes from some `c ∈ F`, so `(Lvl j).card ≤ Cand.card ≤ F.card`.
      have hsubC : (Lvl j).image (fun k => (⟨j, k⟩ : Σ j : Fin (J + 1), Fin (blockQ L j.1))) ⊆ Cand := by
        intro b hb; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).1
      calc (Lvl j).card
          = ((Lvl j).image (fun k => (⟨j, k⟩ : Σ j : Fin (J + 1), Fin (blockQ L j.1)))).card := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
        _ ≤ Cand.card := Finset.card_le_card hsubC
        _ ≤ F.card := Finset.card_image_le
        _ ≤ blockM L 0 / 64 := hF_le
        _ = blockM L j.1 / 64 := by rw [hj0]
    · -- Level `j.1 ≥ 1`: every `k ∈ Lvl j` came from some `c ∈ F` with `climbLvl c = j`,
      -- so its child at level `j.1 - 1` containing `c` is bad! Different `k`'s give different children.
      let j' : Fin (J + 1) := ⟨j.1 - 1, by omega⟩
      have hbad_child : ∀ k ∈ Lvl j, ∃ k' : Fin (blockQ L j'.1),
          isBad j' k' ∧ blockCells L j'.1 k' ⊆ blockCells L j.1 k := by
        intro k hk
        have hC : (⟨j, k⟩ : Σ j : Fin (J + 1), Fin (blockQ L j.1)) ∈ Cand :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).1
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hC
        have hpos : 0 < (climbLvl c).1 := by
          have : climbLvl c = j := congrArg Sigma.fst hc
          rw [this]; omega
        have hpb := hclimb_prev_bad c hpos
        have hce : climbLvl c = j := congrArg Sigma.fst hc
        have hjeq : (⟨(climbLvl c).1 - 1, by omega⟩ : Fin (J + 1)) = j' := Fin.ext (by simp [j', hce])
        have hpb' : isBad j' (blkIdx j' c) := by
          revert hpb
          generalize (⟨(climbLvl c).1 - 1, by omega⟩ : Fin (J + 1)) = j0 at hjeq ⊢
          subst hjeq; intro h; exact h
        refine ⟨blkIdx j' c, hpb', ?_⟩
        refine blockCells_subset_of_not_disjoint (by dsimp [j']; omega) ?_
        rw [Finset.not_disjoint_iff]
        refine ⟨c, hmem_blkIdx j' c, ?_⟩
        have hk_eq : blkIdx (climbLvl c) c = (hce.symm ▸ k) := by
          cases hc; rfl
        have : c ∈ blockCells L (climbLvl c).1 (blkIdx (climbLvl c) c) := hmem_blkIdx _ c
        rw [hk_eq] at this
        rcases j with ⟨jv, hjv⟩; revert this; cases hce; intro h; exact h
      let childOf (k : Fin (blockQ L j.1)) : Fin (blockQ L j'.1) :=
        if hk : k ∈ Lvl j then Classical.choose (hbad_child k hk)
        else ⟨0, by
          have ⟨_, hqmul, _⟩ := blockQ_mul_blockD (Nat.lt_succ_iff.mp j'.2) hL
          have hd_pos : 0 < blockD j'.1 := by unfold blockD; positivity
          have : 0 < blockQ L j'.1 := by
            by_contra h0; push Not at h0
            have hq0 : blockQ L j'.1 = 0 := Nat.eq_zero_of_le_zero h0
            rw [hq0, zero_mul] at hqmul
            exact (Nat.pos_of_ne_zero (by positivity : 2 ^ L ≠ 0)).ne hqmul
          exact this⟩
      have hchild_inj : Set.InjOn childOf (Lvl j : Set _) := by
        intro k₁ hk1 k₂ hk2 heq
        have hs1 := (Classical.choose_spec (hbad_child k₁ hk1)).2
        have hs2 := (Classical.choose_spec (hbad_child k₂ hk2)).2
        dsimp only [childOf] at heq
        have hk1' : k₁ ∈ Lvl j := hk1; have hk2' : k₂ ∈ Lvl j := hk2; simp only [hk1', hk2', ↓reduceDIte] at heq
        obtain ⟨x, hx⟩ := blockCells_nonempty hL (Nat.lt_succ_iff.mp j'.2) (Classical.choose (hbad_child k₁ hk1))
        have hx1 : x ∈ blockCells L j.1 k₁ := hs1 hx
        have hx2 : x ∈ blockCells L j.1 k₂ := hs2 (heq ▸ hx)
        have h1 : x.val / blockD j.1 = k₁.val := (Finset.mem_filter.mp hx1).2
        have h2 : x.val / blockD j.1 = k₂.val := (Finset.mem_filter.mp hx2).2
        exact Fin.ext (by omega)
      have hchild_bad : (Lvl j).image childOf ⊆ Finset.univ.filter (fun k' => isBad j' k') := by
        intro k' hk'
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hk'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [childOf]; simp only [hk, ↓reduceDIte]
        exact (Classical.choose_spec (hbad_child k hk)).1
      have hj'_lt : j'.1 < J := by dsimp [j']; omega
      have hsucc : j'.1 + 1 = j.1 := by dsimp [j']; omega
      calc (Lvl j).card = ((Lvl j).image childOf).card := (Finset.card_image_of_injOn hchild_inj).symm
        _ ≤ (Finset.univ.filter (fun k' => isBad j' k')).card := Finset.card_le_card hchild_bad
        _ ≤ blockM L (j'.1 + 1) / 64 := by convert hgood.1 j' hj'_lt
        _ = blockM L j.1 / 64 := by rw [hsucc]
  -- 4. Apply Hall matching (`section4_hall_box_matching`) at each level `j`!
  have hHall : ∀ j : Fin (J + 1),
      ∃ assign : {k : Fin (blockQ L j.1) // k ∈ Lvl j} → Fin (blockM L j.1),
        Function.Injective assign ∧
        ∀ k : {k : Fin (blockQ L j.1) // k ∈ Lvl j},
          ∃ t : Fin (blockR j.1), avail j k.1 t ∧ box j k.1 t = assign k := fun j => by
    refine section4_hall_box_matching (block_arith_bounds j.1).2.1 (box j) (fun U hU => by convert hbox j U hU) (avail j) (Lvl j) (hLvl_card j) ?_
    intro k hk
    have hnb := hLvl_good j k hk
    dsimp only [isBad] at hnb; omega
  let assign (j : Fin (J + 1)) := Classical.choose (hHall j)
  have hassign_inj : ∀ j, Function.Injective (assign j) := fun j => (Classical.choose_spec (hHall j)).1
  have hassign_tok : ∀ j k, ∃ t : Fin (blockR j.1), avail j k.1 t ∧ box j k.1 t = assign j k :=
    fun j => (Classical.choose_spec (hHall j)).2
  let pickTok (b : Σ j : Fin (J + 1), Fin (blockQ L j.1)) (hb : b ∈ MaxCand) : BlockToken L :=
    ⟨b.1, b.2, Classical.choose (hassign_tok b.1 ⟨b.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)⟩
  let C : Finset (BlockToken L) := MaxCand.attach.image (fun b => pickTok b.1 b.2)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · -- Nonempty
    obtain ⟨c₀, hc₀⟩ := hF_ne
    obtain ⟨b', hb'M, _⟩ := hcover_cand ⟨climbLvl c₀, blkIdx (climbLvl c₀) c₀⟩ (Finset.mem_image_of_mem _ hc₀)
    exact ⟨pickTok b' hb'M, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨b', hb'M⟩)⟩
  · -- Every chosen token is available
    intro s hs
    obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp hs
    dsimp only [pickTok]; exact (Classical.choose_spec (hassign_tok b.1 ⟨b.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)).1
  · -- Pairwise disjoint blocks AND distinct boxes at same level
    intro s₁ hs1 s₂ hs2 hne
    obtain ⟨⟨b₁, hb1⟩, _, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨⟨b₂, hb2⟩, _, rfl⟩ := Finset.mem_image.mp hs2
    have hb_ne : b₁ ≠ b₂ := fun h => hne (by subst h; rfl)
    refine ⟨hMax_disj b₁ hb1 b₂ hb2 hb_ne, ?_⟩
    intro heq
    have h1 := (Classical.choose_spec (hassign_tok b₁.1 ⟨b₁.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩⟩)).2
    have h2 := (Classical.choose_spec (hassign_tok b₂.1 ⟨b₂.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩⟩)).2
    rcases b₁ with ⟨j₁, k₁⟩; rcases b₂ with ⟨j₂, k₂⟩
    dsimp only [pickTok] at heq h1 h2 hb_ne ⊢
    subst heq
    intro hbox_eq
    have hkinj : (⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩⟩ : {k // k ∈ Lvl j₁}) =
        ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩⟩ :=
      hassign_inj j₁ (h1.symm.trans (hbox_eq.trans h2))
    exact hb_ne (by cases hkinj; rfl)
  · -- Covers `F`
    intro c hc
    obtain ⟨b', hb'M, hsub⟩ := hcover_cand ⟨climbLvl c, blkIdx (climbLvl c) c⟩ (Finset.mem_image_of_mem _ hc)
    exact Finset.mem_biUnion.mpr ⟨pickTok b' hb'M,
      Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨b', hb'M⟩),
      hsub (hmem_blkIdx (climbLvl c) c)⟩

set_option maxHeartbeats 800000 in
open Classical in
/-- Lemma 4 (Section 5 of paper): Under independent token unavailability probability `≤ (2p)^h`
with `p ≤ 2^-60` and `h ≥ 1`, the probability that `blockSystemGood` fails is at most
`Real.exp (-(h : ℝ) * (2 ^ L : ℝ) / (2 ^ 24 * (L : ℝ) ^ 4))` for all `L ≥ 64`. -/
theorem lemma4_blockSystem_fail_prob_le {L h : ℕ} (hL : 64 ≤ L) (hh : 1 ≤ h)
    {Ω : BlockToken L → Type*} [∀ τ, Fintype (Ω τ)]
    (w : ∀ τ, Ω τ → ℝ) (hw_nn : ∀ τ x, 0 ≤ w τ x) (hw_sum : ∀ τ, ∑ x : Ω τ, w τ x = 1)
    (Unavail : ∀ τ, Ω τ → Prop) [∀ τ, DecidablePred (Unavail τ)]
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / (2 ^ 60 : ℝ))
    (hunavail_le : ∀ τ, ∑ x ∈ Finset.univ.filter (Unavail τ), w τ x ≤ (2 * p) ^ h) :
    ∑ f ∈ Finset.univ.filter (fun f : ∀ τ, Ω τ =>
        ¬ blockSystemGood (L := L) (fun j k t => ¬ Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))),
      (∏ τ : BlockToken L, w τ (f τ)) ≤
      Real.exp (-(h : ℝ) * (2 ^ L : ℝ) / (2 ^ 24 * (L : ℝ) ^ 4)) := by
  classical
  set J := blockMaxLevel L
  have hL40 : 40 ≤ L := by omega
  have ⟨hM_pos, hM_zero, hJ_le⟩ := blockMaxLevel_props hL40
  have hprod_nn : ∀ f : ∀ τ, Ω τ, 0 ≤ ∏ τ : BlockToken L, w τ (f τ) :=
    fun f => Finset.prod_nonneg fun τ _ => hw_nn τ (f τ)
  -- Define threshold `b_j` of bad blocks at level `j`.
  let bThr (j : Fin (J + 1)) : ℕ :=
    if j.1 < J then blockM L (j.1 + 1) / 64 + 1 else 1
  let LevelFail (j : Fin (J + 1)) (f : ∀ τ, Ω τ) : Prop :=
    bThr j ≤ (Finset.univ.filter (fun k : Fin (blockQ L j.1) =>
      blockR j.1 / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR j.1) =>
        Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))).card)).card
  -- Step 1: Failure of `blockSystemGood` implies `∃ j, LevelFail j f`.
  have hsub_fail : Finset.univ.filter (fun f : ∀ τ, Ω τ =>
        ¬ blockSystemGood (L := L) (fun j k t => ¬ Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))) ⊆
      Finset.univ.biUnion (fun j : Fin (J + 1) => Finset.univ.filter (LevelFail j)) := by
    intro f hf
    have hng := (Finset.mem_filter.mp hf).2
    have hcomp : ∀ j k, (Finset.univ.filter (fun t : Fin (blockR j.1) => ¬ Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))).card +
        (Finset.univ.filter (fun t : Fin (blockR j.1) => Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))).card = blockR j.1 := by
      intro j k
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      have hun : Finset.univ.filter (fun t : Fin (blockR j.1) => ¬ Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩)) ∪
          Finset.univ.filter (fun t : Fin (blockR j.1) => Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩)) = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (Classical.em _).symm
      rw [hun, Finset.card_univ, Fintype.card_fin]
    have hbad_iff : ∀ j k,
        (Finset.univ.filter (fun t : Fin (blockR j.1) => ¬ Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))).card < blockR j.1 / 2 →
        blockR j.1 / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR j.1) => Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))).card := by
      intro j k hlt
      have hEven := (block_arith_bounds j.1).1
      have hc := hcomp j k
      obtain ⟨r2, hr2⟩ := hEven; omega
    unfold blockSystemGood at hng
    rw [not_and_or] at hng
    rcases hng with h1 | h2
    · push Not at h1
      obtain ⟨j, hj_lt, hgt⟩ := h1
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩⟩
      dsimp only [LevelFail, bThr]; rw [ite_eq_left_of_eq_true _ _ (eq_true hj_lt)]
      have hsubk : Finset.univ.filter (fun k : Fin (blockQ L j.1) =>
          (Finset.univ.filter (fun t : Fin (blockR j.1) => ¬ Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))).card < blockR j.1 / 2) ⊆
          Finset.univ.filter (fun k : Fin (blockQ L j.1) =>
            blockR j.1 / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR j.1) =>
              Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))).card) :=
        fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, hbad_iff j k (Finset.mem_filter.mp hk).2⟩
      have := Finset.card_le_card hsubk; omega
    · push Not at h2
      obtain ⟨k, hlt⟩ := h2
      let jJ : Fin (J + 1) := ⟨J, Nat.lt_succ_self J⟩
      refine Finset.mem_biUnion.mpr ⟨jJ, Finset.mem_univ jJ, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩⟩
      dsimp only [LevelFail, bThr]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl J))]
      have hmem : k ∈ Finset.univ.filter (fun k : Fin (blockQ L J) =>
          blockR J / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR J) =>
            Unavail ⟨jJ, k, t⟩ (f ⟨jJ, k, t⟩))).card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hbad_iff jJ k hlt⟩
      exact Finset.one_le_card.mpr ⟨k, hmem⟩
  -- Step 2: Bound each level `j` via `indep_prod_two_level_bad_count_le`.
  have hlevel_bound : ∀ j : Fin (J + 1),
      ∑ f ∈ Finset.univ.filter (LevelFail j), (∏ τ : BlockToken L, w τ (f τ)) ≤
        Real.exp (-9 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) := by
    intro j
    -- Marginalize out all tokens not at level `j`.
    let TokJ := Fin (blockQ L j.1) × Fin (blockR j.1)
    let RestTok := {τ : BlockToken L // τ.1 ≠ j}
    let splitE : (∀ τ : BlockToken L, Ω τ) ≃ ((∀ k t, Ω ⟨j, k, t⟩) × (∀ r : RestTok, Ω r.1)) :=
      { toFun := fun f => (fun k t => f ⟨j, k, t⟩, fun r => f r.1)
        invFun := fun fg ⟨j', k', t'⟩ =>
          if h : j' = j then by subst h; exact fg.1 k' t'
          else fg.2 ⟨⟨j', k', t'⟩, h⟩
        left_inv := fun f => by
          funext ⟨j', k', t'⟩; dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨g, r⟩ => by
          refine Prod.ext ?_ ?_
          · funext k t; simp
          · funext ⟨⟨j', k', t'⟩, hτ⟩; simp [hτ] }
    have hmarg : ∑ f ∈ Finset.univ.filter (LevelFail j), (∏ τ : BlockToken L, w τ (f τ)) =
        ∑ g ∈ Finset.univ.filter (fun g : ∀ k t, Ω ⟨j, k, t⟩ =>
          bThr j ≤ (Finset.univ.filter (fun k : Fin (blockQ L j.1) =>
            blockR j.1 / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR j.1) =>
              Unavail ⟨j, k, t⟩ (g k t))).card)).card),
          (∏ k : Fin (blockQ L j.1), ∏ t : Fin (blockR j.1), w ⟨j, k, t⟩ (g k t)) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      have h1 : ∑ f : ∀ τ, Ω τ, (if LevelFail j f then ∏ τ, w τ (f τ) else 0) =
          ∑ gr : (∀ k t, Ω ⟨j, k, t⟩) × (∀ r : RestTok, Ω r.1),
            if bThr j ≤ (Finset.univ.filter (fun k : Fin (blockQ L j.1) =>
              blockR j.1 / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR j.1) =>
                Unavail ⟨j, k, t⟩ (gr.1 k t))).card)).card
            then (∏ k, ∏ t, w ⟨j, k, t⟩ (gr.1 k t)) * (∏ r : RestTok, w r.1 (gr.2 r)) else 0 := by
        refine Fintype.sum_equiv splitE _ _ fun f => ?_
        have hprod : ∏ τ : BlockToken L, w τ (f τ) =
            (∏ k : Fin (blockQ L j.1), ∏ t : Fin (blockR j.1), w ⟨j, k, t⟩ (f ⟨j, k, t⟩)) *
            (∏ r : RestTok, w r.1 (f r.1)) := by
          let S_j : Finset (BlockToken L) := Finset.univ.filter (fun τ => τ.1 = j)
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun τ : BlockToken L => τ.1 = j)]
          congr 1
          · rw [← Fintype.prod_prod_type']
            refine Finset.prod_bij (fun τ hτ => ((Finset.mem_filter.mp hτ).2 ▸ τ.2.1, (Finset.mem_filter.mp hτ).2 ▸ τ.2.2)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro ⟨j₁, k₁, t₁⟩ h1 ⟨j₂, k₂, t₂⟩ h2 heq
              have hj1 : j₁ = j := (Finset.mem_filter.mp h1).2
              have hj2 : j₂ = j := (Finset.mem_filter.mp h2).2
              subst hj1; subst hj2; dsimp at heq
              cases heq; rfl
            · intro ⟨k, t⟩ _
              exact ⟨⟨j, k, t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
            · intro ⟨j₁, k₁, t₁⟩ h1
              have hj1 : j₁ = j := (Finset.mem_filter.mp h1).2
              subst hj1; rfl
          · refine Finset.prod_bij (fun τ hτ => (⟨τ, (Finset.mem_filter.mp hτ).2⟩ : RestTok)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro ⟨τ, hτ⟩ _; exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩, rfl⟩
            · intro _ _; rfl
        simp only [splitE, Equiv.coe_fn_mk, LevelFail, hprod]
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : bThr j ≤ (Finset.univ.filter (fun k : Fin (blockQ L j.1) =>
          blockR j.1 / 2 ≤ (Finset.univ.filter (fun t : Fin (blockR j.1) =>
            Unavail ⟨j, k, t⟩ (g k t))).card)).card
      · simp only [hg, ↓reduceIte]
        rw [← Finset.mul_sum]
        have hrsum : ∑ r : ∀ x : RestTok, Ω x.1, ∏ x : RestTok, w x.1 (r x) = 1 := by
          rw [← Fintype.prod_sum]; simp [hw_sum]
        rw [hrsum, mul_one]
      · simp only [hg, ↓reduceIte, Finset.sum_const_zero]
    rw [hmarg]
    -- Apply `indep_prod_two_level_bad_count_le`!
    have h2lvl := indep_prod_two_level_bad_count_le
      (fun k t => w ⟨j, k, t⟩) (fun k t => hw_nn ⟨j, k, t⟩) (fun k t => hw_sum ⟨j, k, t⟩)
      (fun k t => Unavail ⟨j, k, t⟩) (by positivity : (0 : ℝ) ≤ (2 * p) ^ h)
      (fun k t => hunavail_le ⟨j, k, t⟩) (bThr j) (blockR j.1 / 2)
    simp only [Fintype.card_fin] at h2lvl
    by_cases hbq : blockQ L j.1 < bThr j
    · rw [Nat.choose_eq_zero_of_lt hbq] at h2lvl; simp only [Nat.cast_zero, zero_mul] at h2lvl
      exact le_trans h2lvl (le_of_lt (Real.exp_pos _))
    · push Not at hbq
      -- Bound `(choose r (r/2)) * ((2p)^h)^(r/2) ≤ exp(-10 * h * r)`
      have hEven := (block_arith_bounds j.1).1
      have h512 := (block_arith_bounds j.1).2.1
      have hR_ge := (block_arith_bounds j.1).2.2.1
      have hblk_prob : (Nat.choose (blockR j.1) (blockR j.1 / 2) : ℝ) * ((2 * p) ^ h) ^ (blockR j.1 / 2) ≤
          Real.exp (-10 * (h : ℝ) * (blockR j.1 : ℝ)) := by
        obtain ⟨r2, hr2⟩ := hEven
        have hr_half : blockR j.1 / 2 = r2 := by omega
        have hch : (Nat.choose (blockR j.1) (blockR j.1 / 2) : ℝ) ≤ (2 : ℝ) ^ (blockR j.1) := by
          exact_mod_cast Nat.choose_le_two_pow (blockR j.1) (blockR j.1 / 2)
        have h2p : 2 * p ≤ (1 / 2 : ℝ) ^ 59 := by
          have : (1 / (2 ^ 60 : ℝ)) = (1 / 2 : ℝ) ^ 60 := by norm_num
          rw [this] at hp; norm_num at hp ⊢; linarith
        have hstep : (Nat.choose (blockR j.1) (blockR j.1 / 2) : ℝ) * ((2 * p) ^ h) ^ (blockR j.1 / 2) ≤
            ((1 / 2 : ℝ) ^ 27) ^ (h * blockR j.1) := by
          calc (Nat.choose (blockR j.1) (blockR j.1 / 2) : ℝ) * ((2 * p) ^ h) ^ (blockR j.1 / 2)
              ≤ (2 : ℝ) ^ (blockR j.1) * (((1 / 2 : ℝ) ^ 59) ^ h) ^ r2 := by
                rw [show ((2 * p) ^ h) ^ (blockR j.1 / 2) = ((2 * p) ^ h) ^ r2 by rw [hr_half]]
                exact mul_le_mul hch (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2p h) r2)
                  (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (r2 + r2) * (1 / 2 : ℝ) ^ (59 * h * r2) := by
                rw [hr2, ← pow_mul, ← pow_mul]; ring_nf
            _ ≤ (2 : ℝ) ^ (2 * h * r2) * (1 / 2 : ℝ) ^ (59 * h * r2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
            _ = ((1 / 2 : ℝ) ^ 57) ^ (h * r2) := by
                have h59 : (2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 59 = (1 / 2 : ℝ) ^ 57 := by
                  rw [show (59 : ℕ) = 2 + 57 by rfl, pow_add]; ring
                rw [← h59, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, mul_assoc]
            _ ≤ ((1 / 2 : ℝ) ^ 54) ^ (h * r2) := by
                refine pow_le_pow_left₀ (by positivity) ?_ _
                exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = ((1 / 2 : ℝ) ^ 27) ^ (h * blockR j.1) := by
                rw [hr2, ← pow_mul, ← pow_mul]; congr 1; ring
        -- `(1/2)^27 ≤ exp(-10)` since `exp(10) < 2^27` (using `exp(1) < 3`, `3^10 = 59049 < 2^27`).
        have hexp10 : (1 / 2 : ℝ) ^ 27 ≤ Real.exp (-10) := by
          rw [Real.exp_neg]
          have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
          have h10 : Real.exp 10 ≤ 3 ^ 10 := by
            have : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
            rw [this]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 10
          have hinv : (Real.exp 10)⁻¹ ≥ (3 ^ 10 : ℝ)⁻¹ :=
            inv_anti₀ (Real.exp_pos 10) h10
          have h3_le : (3 ^ 10 : ℝ) ≤ (2 ^ 27 : ℝ) := by exact_mod_cast (by decide : 3 ^ 10 ≤ 2 ^ 27)
          have h12 : (1 / 2 : ℝ) ^ 27 = (2 ^ 27 : ℝ)⁻¹ := by rw [one_div, inv_pow]
          calc (1 / 2 : ℝ) ^ 27 = (2 ^ 27 : ℝ)⁻¹ := h12
            _ ≤ (3 ^ 10 : ℝ)⁻¹ := inv_anti₀ (by positivity) h3_le
            _ ≤ (Real.exp 10)⁻¹ := hinv
        calc (Nat.choose (blockR j.1) (blockR j.1 / 2) : ℝ) * ((2 * p) ^ h) ^ (blockR j.1 / 2)
            ≤ ((1 / 2 : ℝ) ^ 27) ^ (h * blockR j.1) := hstep
          _ ≤ (Real.exp (-10)) ^ (h * blockR j.1) := pow_le_pow_left₀ (by positivity) hexp10 _
          _ = Real.exp (-10 * (h : ℝ) * (blockR j.1 : ℝ)) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      -- Bound `bThr j ≥ 2^L / (256 * blockA (j+1) * blockD j)` and `3 * q_j / bThr j ≤ exp(r_j)`.
      have hb_pos : 1 ≤ bThr j := by dsimp [bThr]; split_ifs <;> omega
      have hb_geR : (2 ^ L : ℝ) / (256 * (blockA (j.1 + 1) : ℝ) * (blockD j.1 : ℝ)) ≤ (bThr j : ℝ) := by
        dsimp only [bThr]
        have hAd_pos : (0 : ℝ) < (blockA (j.1 + 1) : ℝ) * (blockD j.1 : ℝ) := by unfold blockA blockD; positivity
        split_ifs with hjlt
        · have hdiv_ge : (2 ^ L : ℝ) / ((blockA (j.1 + 1) : ℝ) * (blockD (j.1 + 1) : ℝ)) - 1 ≤ (blockM L (j.1 + 1) : ℝ) := by
            have h1 := Nat.lt_div_mul_add (a := 2 ^ L) (b := blockA (j.1 + 1) * blockD (j.1 + 1))
              (by unfold blockA blockD; positivity)
            have h1R : (2 ^ L : ℝ) < ((blockM L (j.1 + 1) : ℝ) + 1) * ((blockA (j.1 + 1) : ℝ) * (blockD (j.1 + 1) : ℝ)) := by
              unfold blockM; exact_mod_cast (by linarith : 2 ^ L < (2 ^ L / (blockA (j.1 + 1) * blockD (j.1 + 1)) + 1) * (blockA (j.1 + 1) * blockD (j.1 + 1)))
            have hpos2 : (0 : ℝ) < (blockA (j.1 + 1) : ℝ) * (blockD (j.1 + 1) : ℝ) := by unfold blockA blockD; positivity
            rw [sub_le_iff_le_add, div_le_iff₀ hpos2]; linarith
          have hd_next : (blockD (j.1 + 1) : ℝ) = 2 * (blockD j.1 : ℝ) := by
            unfold blockD; rw [show 24 + (j.1 + 1) = (24 + j.1) + 1 by omega, pow_succ]; push_cast; ring
          have hm1 : 1 ≤ blockM L (j.1 + 1) := hM_pos (j.1 + 1) (by omega)
          have h64 : (blockM L (j.1 + 1) : ℝ) / 64 ≤ ((blockM L (j.1 + 1) / 64 + 1 : ℕ) : ℝ) := by
            have := Nat.lt_div_mul_add (a := blockM L (j.1 + 1)) (b := 64) (by omega)
            have hR : (blockM L (j.1 + 1) : ℝ) < ((blockM L (j.1 + 1) / 64 + 1 : ℕ) : ℝ) * 64 := by
              exact_mod_cast (by linarith : blockM L (j.1 + 1) < (blockM L (j.1 + 1) / 64 + 1) * 64)
            linarith
          have hm_ge2 : (2 ^ L : ℝ) / (2 * ((blockA (j.1 + 1) : ℝ) * (blockD (j.1 + 1) : ℝ))) ≤ (blockM L (j.1 + 1) : ℝ) := by
            have hm1R : (1 : ℝ) ≤ (blockM L (j.1 + 1) : ℝ) := by exact_mod_cast hm1
            have hhalf : (2 ^ L : ℝ) / (2 * ((blockA (j.1 + 1) : ℝ) * (blockD (j.1 + 1) : ℝ))) =
                ((2 ^ L : ℝ) / ((blockA (j.1 + 1) : ℝ) * (blockD (j.1 + 1) : ℝ))) / 2 := by ring
            rw [hhalf]; linarith
          rw [hd_next] at hm_ge2
          have : (2 ^ L : ℝ) / (256 * (blockA (j.1 + 1) : ℝ) * (blockD j.1 : ℝ)) =
              ((2 ^ L : ℝ) / (2 * ((blockA (j.1 + 1) : ℝ) * (2 * (blockD j.1 : ℝ))))) / 64 := by ring
          rw [this]; linarith
        · -- `j.1 = J`, so `blockM L (J + 1) = 0`, meaning `2^L < blockA (J+1) * blockD (J+1)`.
          have hj_eq : j.1 = J := by omega
          rw [hj_eq]
          have hlt : 2 ^ L < blockA (J + 1) * blockD (J + 1) := by
            by_contra hge; push Not at hge
            have hpos := Nat.div_pos hge (by unfold blockA blockD; positivity)
            have h0 : 2 ^ L / (blockA (J + 1) * blockD (J + 1)) = 0 := hM_zero
            omega
          have hltR : (2 ^ L : ℝ) < (blockA (J + 1) : ℝ) * (blockD (J + 1) : ℝ) := by exact_mod_cast hlt
          have hd_next : (blockD (J + 1) : ℝ) = 2 * (blockD J : ℝ) := by
            unfold blockD; rw [show 24 + (J + 1) = (24 + J) + 1 by omega, pow_succ]; push_cast; ring
          rw [hd_next] at hltR
          have hnn : (0 : ℝ) ≤ (blockA (J + 1) : ℝ) * (blockD J : ℝ) := by positivity
          rw [Nat.cast_one, div_le_one (by unfold blockA blockD; positivity)]
          linarith
      -- Bound `3 * q_j / bThr j ≤ exp (blockR j.1)`
      have hqb_exp : 3 * (blockQ L j.1 : ℝ) / (bThr j : ℝ) ≤ Real.exp (blockR j.1 : ℝ) := by
        have ⟨_, hqmul, _⟩ := blockQ_mul_blockD (Nat.lt_succ_iff.mp j.2) hL40
        have hqR : (blockQ L j.1 : ℝ) = (2 ^ L : ℝ) / (blockD j.1 : ℝ) := by
          have hd_ne : (blockD j.1 : ℝ) ≠ 0 := by unfold blockD; positivity
          rw [eq_div_iff hd_ne]; exact_mod_cast hqmul
        have hqb_le : 3 * (blockQ L j.1 : ℝ) / (bThr j : ℝ) ≤ 768 * (blockA (j.1 + 1) : ℝ) := by
          have hbpos : (0 : ℝ) < (bThr j : ℝ) := by exact_mod_cast hb_pos
          rw [div_le_iff₀ hbpos, hqR]
          have hApos : (0 : ℝ) < (blockA (j.1 + 1) : ℝ) := by unfold blockA; positivity
          have hdpos : (0 : ℝ) < (blockD j.1 : ℝ) := by unfold blockD; positivity
          have := mul_le_mul_of_nonneg_left hb_geR (show (0 : ℝ) ≤ 768 * (blockA (j.1 + 1) : ℝ) by positivity)
          have hsimp : 768 * (blockA (j.1 + 1) : ℝ) * ((2 ^ L : ℝ) / (256 * (blockA (j.1 + 1) : ℝ) * (blockD j.1 : ℝ))) =
              3 * ((2 ^ L : ℝ) / (blockD j.1 : ℝ)) := by field_simp; ring
          linarith
        -- `768 * blockA (j+1) = 49152 * (j+2)^2 ≤ exp(blockR j.1)` since `blockR j.1 ≥ 512` and `blockR j.1 ≥ j + 2`.
        have hR_ge_j2 : (j.1 + 2 : ℝ) ^ 2 ≤ (blockR j.1 : ℝ) ^ 2 := by
          have h1 : j.1 + 2 ≤ blockR j.1 := by
            have hA := (block_arith_bounds j.1).2.2.2.1
            have h5 := (block_arith_bounds j.1).2.1
            -- Since `blockA j = 64*(j+1)^2 ≤ 16*(blockR j)^2`, `2*(j+1) ≤ blockR j`, and `512 ≤ blockR j`.
            unfold blockA at hA; nlinarith
          have h1R : (j.1 + 2 : ℝ) ≤ (blockR j.1 : ℝ) := by exact_mod_cast h1
          nlinarith
        have h512R : (512 : ℝ) ≤ (blockR j.1 : ℝ) := by exact_mod_cast h512
        -- Use `x^2 ≤ exp(x)`? Even easier: `exp(x) ≥ 1 + x + x^2/2 + x^3/6 + x^4/24`!
        -- Actually `Real.pow_div_factorial_le_exp x (by positivity) 4`: `x^4 / 24 ≤ exp x`!
        -- Since `x = blockR j.1 ≥ 512`, `x^4 / 24 ≥ 512^2 / 24 * x^2 > 10922 * x^2` — wait we need `49152 * x^2 ≤ exp x`:
        -- Use degree 5! `x^5 / 120 ≤ exp x`, and `512^3 / 120 > 10^6 > 49152`!
        have hexp5 : (blockR j.1 : ℝ) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (blockR j.1 : ℝ) :=
          Real.pow_div_factorial_le_exp (blockR j.1 : ℝ) (by positivity) 5
        have hA_eq : 768 * (blockA (j.1 + 1) : ℝ) = 49152 * (j.1 + 2 : ℝ) ^ 2 := by
          unfold blockA; push_cast; ring
        have hpoly : 49152 * (blockR j.1 : ℝ) ^ 2 ≤ (blockR j.1 : ℝ) ^ 5 / (Nat.factorial 5 : ℝ) := by
          norm_num [Nat.factorial]
          have hcube : (512 : ℝ) ^ 3 ≤ (blockR j.1 : ℝ) ^ 3 := by nlinarith
          have hsq_nn : (0 : ℝ) ≤ (blockR j.1 : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        calc 3 * (blockQ L j.1 : ℝ) / (bThr j : ℝ)
            ≤ 768 * (blockA (j.1 + 1) : ℝ) := hqb_le
          _ = 49152 * (j.1 + 2 : ℝ) ^ 2 := hA_eq
          _ ≤ 49152 * (blockR j.1 : ℝ) ^ 2 := by linarith
          _ ≤ (blockR j.1 : ℝ) ^ 5 / (Nat.factorial 5 : ℝ) := hpoly
          _ ≤ Real.exp (blockR j.1 : ℝ) := hexp5
      -- Combine `h2lvl`, `choose_le_three_mul_div_pow`, `hblk_prob`, `hqb_exp`:
      have hcomb : (Nat.choose (blockQ L j.1) (bThr j) : ℝ) *
            ((Nat.choose (blockR j.1) (blockR j.1 / 2) : ℝ) * ((2 * p) ^ h) ^ (blockR j.1 / 2)) ^ (bThr j) ≤
          Real.exp (-9 * (h : ℝ) * (blockR j.1 : ℝ) * (bThr j : ℝ)) := by
        have hchq : (Nat.choose (blockQ L j.1) (bThr j) : ℝ) ≤ (Real.exp (blockR j.1 : ℝ)) ^ (bThr j) :=
          le_trans (choose_le_three_mul_div_pow _ _ hb_pos) (pow_le_pow_left₀ (by positivity) hqb_exp _)
        calc (Nat.choose (blockQ L j.1) (bThr j) : ℝ) *
              ((Nat.choose (blockR j.1) (blockR j.1 / 2) : ℝ) * ((2 * p) ^ h) ^ (blockR j.1 / 2)) ^ (bThr j)
            ≤ (Real.exp (blockR j.1 : ℝ)) ^ (bThr j) * (Real.exp (-10 * (h : ℝ) * (blockR j.1 : ℝ))) ^ (bThr j) :=
              mul_le_mul hchq (pow_le_pow_left₀ (by positivity) hblk_prob _) (by positivity) (by positivity)
          _ = Real.exp ((bThr j : ℝ) * (blockR j.1 : ℝ) + (bThr j : ℝ) * (-10 * (h : ℝ) * (blockR j.1 : ℝ))) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          _ ≤ Real.exp (-9 * (h : ℝ) * (blockR j.1 : ℝ) * (bThr j : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
              have hrb : (0 : ℝ) ≤ (bThr j : ℝ) * (blockR j.1 : ℝ) := by positivity
              nlinarith
      -- Finally lower-bound `blockR j.1 * bThr j ≥ 2^L / (2^25 * L^4)`.
      have hrb_ge : (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4) ≤ (blockR j.1 : ℝ) * (bThr j : ℝ) := by
        have hR_geR : (blockD j.1 : ℝ) / (4 * (blockA j.1 : ℝ)) ≤ (blockR j.1 : ℝ) := by
          have h1 : blockD j.1 / (2 * blockA j.1) ≤ blockR j.1 := hR_ge
          have h2 : (blockD j.1 : ℝ) / (2 * (blockA j.1 : ℝ)) - 1 ≤ ((blockD j.1 / (2 * blockA j.1) : ℕ) : ℝ) := by
            have hlt := Nat.lt_div_mul_add (a := blockD j.1) (b := 2 * blockA j.1) (by unfold blockA; positivity)
            have hltR : (blockD j.1 : ℝ) < (((blockD j.1 / (2 * blockA j.1) : ℕ) : ℝ) + 1) * (2 * (blockA j.1 : ℝ)) := by
              exact_mod_cast (by linarith : blockD j.1 < (blockD j.1 / (2 * blockA j.1) + 1) * (2 * blockA j.1))
            rw [sub_le_iff_le_add, div_le_iff₀ (by unfold blockA; positivity)]; linarith
          have h512R : (512 : ℝ) ≤ (blockR j.1 : ℝ) := by exact_mod_cast h512
          have h1R : ((blockD j.1 / (2 * blockA j.1) : ℕ) : ℝ) ≤ (blockR j.1 : ℝ) := by exact_mod_cast h1
          have hhalf : (blockD j.1 : ℝ) / (4 * (blockA j.1 : ℝ)) = ((blockD j.1 : ℝ) / (2 * (blockA j.1 : ℝ))) / 2 := by ring
          rw [hhalf]; linarith
        have hprod_ge : (2 ^ L : ℝ) / (1024 * (blockA j.1 : ℝ) * (blockA (j.1 + 1) : ℝ)) ≤
            (blockR j.1 : ℝ) * (bThr j : ℝ) := by
          calc (2 ^ L : ℝ) / (1024 * (blockA j.1 : ℝ) * (blockA (j.1 + 1) : ℝ))
              = ((blockD j.1 : ℝ) / (4 * (blockA j.1 : ℝ))) *
                ((2 ^ L : ℝ) / (256 * (blockA (j.1 + 1) : ℝ) * (blockD j.1 : ℝ))) := by
                  have hd_ne : (blockD j.1 : ℝ) ≠ 0 := by unfold blockD; positivity
                  have hA0_ne : (blockA j.1 : ℝ) ≠ 0 := by unfold blockA; positivity
                  have hA1_ne : (blockA (j.1 + 1) : ℝ) ≠ 0 := by unfold blockA; positivity
                  field_simp; ring
            _ ≤ (blockR j.1 : ℝ) * (bThr j : ℝ) :=
                  mul_le_mul hR_geR hb_geR (by unfold blockA blockD; positivity) (by positivity)
        have hAA_le : 1024 * (blockA j.1 : ℝ) * (blockA (j.1 + 1) : ℝ) ≤ 2 ^ 25 * (L : ℝ) ^ 4 := by
          have hj_leL : j.1 + 1 ≤ L := by omega
          have hA0_nat : blockA j.1 ≤ 64 * L ^ 2 := by
            unfold blockA; exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hj_leL 2)
          have hA1_nat : blockA (j.1 + 1) ≤ 256 * L ^ 2 := by
            unfold blockA
            have h2 : j.1 + 1 + 1 ≤ 2 * L := by omega
            calc 64 * (j.1 + 1 + 1) ^ 2 ≤ 64 * (2 * L) ^ 2 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h2 2)
              _ = 256 * L ^ 2 := by ring
          have hnat : 1024 * blockA j.1 * blockA (j.1 + 1) ≤ 2 ^ 25 * L ^ 4 := by
            calc 1024 * blockA j.1 * blockA (j.1 + 1)
                ≤ 1024 * (64 * L ^ 2) * (256 * L ^ 2) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 1024 hA0_nat) hA1_nat
              _ = 2 ^ 24 * L ^ 4 := by ring
              _ ≤ 2 ^ 25 * L ^ 4 := Nat.mul_le_mul_right _ (by decide)
          exact_mod_cast hnat
        refine le_trans ?_ hprod_ge
        exact div_le_div_of_nonneg_left (by positivity) (by unfold blockA; positivity) hAA_le
      refine le_trans h2lvl (le_trans hcomb (Real.exp_le_exp.mpr ?_))
      have hmul := mul_le_mul_of_nonneg_left hrb_ge (show (0 : ℝ) ≤ 9 * (h : ℝ) by positivity)
      have hdiv : -9 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4) =
          -(9 * (h : ℝ) * ((2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4))) := by ring
      rw [hdiv]; linarith
  -- Step 3: Union bound over `J + 1 ≤ L` levels.
  have hunion : ∑ f ∈ Finset.univ.filter (fun f : ∀ τ, Ω τ =>
        ¬ blockSystemGood (L := L) (fun j k t => ¬ Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))),
      (∏ τ : BlockToken L, w τ (f τ)) ≤
      (L : ℝ) * Real.exp (-9 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) := by
    calc ∑ f ∈ Finset.univ.filter (fun f : ∀ τ, Ω τ =>
            ¬ blockSystemGood (L := L) (fun j k t => ¬ Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))),
          (∏ τ : BlockToken L, w τ (f τ))
        ≤ ∑ f ∈ Finset.univ.biUnion (fun j : Fin (J + 1) => Finset.univ.filter (LevelFail j)),
          (∏ τ : BlockToken L, w τ (f τ)) := Finset.sum_le_sum_of_subset_of_nonneg hsub_fail (fun f _ _ => hprod_nn f)
      _ ≤ ∑ j : Fin (J + 1), ∑ f ∈ Finset.univ.filter (LevelFail j), (∏ τ : BlockToken L, w τ (f τ)) := by
          have hbu : ∀ (s : Finset (Fin (J + 1))),
              ∑ f ∈ s.biUnion (fun j => Finset.univ.filter (LevelFail j)), (∏ τ : BlockToken L, w τ (f τ)) ≤
              ∑ j ∈ s, ∑ f ∈ Finset.univ.filter (LevelFail j), (∏ τ : BlockToken L, w τ (f τ)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hsu := Finset.sum_union_inter (s₁ := Finset.univ.filter (LevelFail a))
                (s₂ := s.biUnion (fun j => Finset.univ.filter (LevelFail j)))
                (f := fun f => ∏ τ : BlockToken L, w τ (f τ))
              have hnn : 0 ≤ ∑ f ∈ Finset.univ.filter (LevelFail a) ∩
                  s.biUnion (fun j => Finset.univ.filter (LevelFail j)),
                  (∏ τ : BlockToken L, w τ (f τ)) := Finset.sum_nonneg fun f _ => hprod_nn f
              linarith
          exact hbu Finset.univ
      _ ≤ ∑ _j : Fin (J + 1), Real.exp (-9 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) :=
          Finset.sum_le_sum fun j _ => hlevel_bound j
      _ = ((J + 1 : ℕ) : ℝ) * Real.exp (-9 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (L : ℝ) * Real.exp (-9 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hJ_le) (le_of_lt (Real.exp_pos _))
  -- Step 4: Absorb `(L : ℝ)` into the exponent (`L ≤ exp(7 * h * 2^L / (2^25 * L^4))`).
  have hL_abs : (L : ℝ) ≤ Real.exp (7 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) := by
    have hL5 : L ^ 5 ≤ 2 ^ (L - 25) := by
      have hind : ∀ n : ℕ, 64 ≤ n → n ^ 5 ≤ 2 ^ (n - 25) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hpow : 2 ^ (m + 1 - 25) = 2 * 2 ^ (m - 25) := by
            rw [show m + 1 - 25 = (m - 25) + 1 by omega, pow_succ, mul_comm]
          have h5 : (m + 1) ^ 5 ≤ 2 * m ^ 5 := by
            have hm1 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
            have hm2 : m ≤ m ^ 4 := by
              have : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
              calc m = m * 1 := by ring
                _ ≤ m * m ^ 3 := Nat.mul_le_mul_left m this
                _ = m ^ 4 := by ring
            have hm3 : m ^ 2 ≤ m ^ 4 := by
              have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
              calc m ^ 2 = m ^ 2 * 1 := by ring
                _ ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ this
                _ = m ^ 4 := by ring
            have hm4 : m ^ 3 ≤ m ^ 4 := by
              calc m ^ 3 = m ^ 3 * 1 := by ring
                _ ≤ m ^ 3 * m := Nat.mul_le_mul_left _ (by omega)
                _ = m ^ 4 := by ring
            have h31 : 31 * m ^ 4 ≤ m ^ 5 := by
              calc 31 * m ^ 4 ≤ m * m ^ 4 := Nat.mul_le_mul_right _ (by omega)
                _ = m ^ 5 := by ring
            have hexp : (m + 1) ^ 5 = m ^ 5 + 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 := by ring
            omega
          omega
      exact hind L hL
    have hL5R : (L : ℝ) ^ 5 ≤ (2 ^ L : ℝ) / 2 ^ 25 := by
      have h1 : (L : ℝ) ^ 5 ≤ (2 ^ (L - 25) : ℝ) := by exact_mod_cast hL5
      have h2_nat : 2 ^ L = 2 ^ (L - 25) * 2 ^ 25 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h2 : (2 ^ L : ℝ) = (2 ^ (L - 25) : ℝ) * 2 ^ 25 := by exact_mod_cast h2_nat
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1 : (L : ℝ) ≤ (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4) := by
      have hL4_pos : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
      rw [le_div_iff₀ (by positivity)]
      have : (L : ℝ) * (2 ^ 25 * (L : ℝ) ^ 4) = 2 ^ 25 * (L : ℝ) ^ 5 := by ring
      linarith
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have h2 : (L : ℝ) ≤ 7 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4) := by
      have hpos : (0 : ℝ) ≤ (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4) := by positivity
      have heq : 7 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4) =
          7 * (h : ℝ) * ((2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) := by ring
      rw [heq]; nlinarith
    exact le_trans (by linarith [Real.add_one_le_exp (L : ℝ)]) (Real.exp_le_exp.mpr h2)
  calc ∑ f ∈ Finset.univ.filter (fun f : ∀ τ, Ω τ =>
          ¬ blockSystemGood (L := L) (fun j k t => ¬ Unavail ⟨j, k, t⟩ (f ⟨j, k, t⟩))),
        (∏ τ : BlockToken L, w τ (f τ))
      ≤ (L : ℝ) * Real.exp (-9 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) := hunion
    _ ≤ Real.exp (7 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) *
        Real.exp (-9 * (h : ℝ) * (2 ^ L : ℝ) / (2 ^ 25 * (L : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_right hL_abs (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(h : ℝ) * (2 ^ L : ℝ) / (2 ^ 24 * (L : ℝ) ^ 4)) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ## Section 8: Stage 0 Base Graph `H₀` (Lemma 5) -/

/-- Bipartite graph `bipGraph H` on `Fin U ⊕ Fin U` from an adjacency predicate `H : Fin U → Fin U → Prop`. -/
def bipGraph {U : ℕ} (H : Fin U → Fin U → Prop) : SimpleGraph (Fin U ⊕ Fin U) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr y => H x y
    | Sum.inr y, Sum.inl x => H x y
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

/-- A bipartite graph `H` on `Fin U` has an unmarked witness (a maximal independent set of `bipGraph H`
meeting both sides and disjoint from `ML ⊕ MR`). -/
def HasBipWitness {U : ℕ} (H : Fin U → Fin U → Prop) (ML MR : Finset (Fin U)) : Prop :=
  ∃ I : Finset (Fin U ⊕ Fin U),
    Maximal (fun t : Finset (Fin U ⊕ Fin U) => (bipGraph H).IsIndepSet (t : Set _)) I ∧
    (∀ x ∈ ML, Sum.inl x ∉ I) ∧ (∀ y ∈ MR, Sum.inr y ∉ I) ∧
    (∃ x : Fin U, Sum.inl x ∈ I) ∧ (∃ y : Fin U, Sum.inr y ∈ I)

set_option maxHeartbeats 800000 in
open Classical in
/-- Stage 0 Base Graph Theorem (Lemma 5): for every `L ≥ 64`, with `U₀ = 3 * 2^L`, there exists a
bipartite graph `H₀` on `Fin U₀` such that:
1. Every maximal independent set of `bipGraph H₀` has size `≥ U₀ / 6`.
2. Under independent `p₀ = 2^-60` Bernoulli marking of `ML, MR ⊆ Fin U₀`, the probability that
   `¬ HasBipWitness H₀ ML MR` is at most `Real.exp (-(U₀ : ℝ) / (2^26 * (L : ℝ)^4))`. -/
theorem stage0_base_graph_exists (L : ℕ) (hL : 64 ≤ L) :
    let U₀ := 3 * 2 ^ L
    ∃ H₀ : Fin U₀ → Fin U₀ → Prop,
      (∀ I : Finset (Fin U₀ ⊕ Fin U₀),
        Maximal (fun t : Finset _ => (bipGraph H₀).IsIndepSet (t : Set _)) I →
        U₀ / 6 ≤ I.card) ∧
      (∑ ML : Finset (Fin U₀), ∑ MR : Finset (Fin U₀),
        bernoulliWeight (1 / (2 ^ 60 : ℝ)) ML * bernoulliWeight (1 / (2 ^ 60 : ℝ)) MR *
        (if HasBipWitness H₀ ML MR then (0 : ℝ) else 1)) ≤
        Real.exp (-(U₀ : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4)) := by
  classical
  dsimp only
  set D := 2 ^ L
  set U₀ := 3 * D
  have hL40 : 40 ≤ L := by omega
  obtain ⟨box, hbox⟩ := blockSystem_box_exists hL40
  have hSel_lt : Fintype.card (BlockToken L) < D / 32 := card_BlockToken_lt hL40
  set G := D - Fintype.card (BlockToken L)
  have hG_ge : D / 2 ≤ G := by omega
  -- Construct `CommonGraphData` with `T = D, U = 2, M = 1, D = D, Sel = BlockToken L × Fin 1, G = G`.
  let cfg : CommonGraphData D 2 1 D (BlockToken L × Fin 1) G :=
    { posGrp := fun _ c => c
      negGrp := fun _ c => c
      posGrp_inj := fun _ _ _ h => h
      negGrp_inj := fun _ _ _ h => h
      edgeAdj := fun p q => p.1 = q.1 ∧ p.2 = q.2
      induced_mode := fun _ c₁ c₂ _ _ hne h => hne h.1
      selMode := fun _ => ⟨0, Nat.zero_lt_one⟩
      selSupp := fun s => blockCells L s.1.1.1 s.1.2.1
      selConflict := blockCopyConflict box
      }
  -- Side cardinality of `SideV D 2 (BlockToken L × Fin 1) G` is `2*D + |BlockToken L| + G = 3*D = U₀`.
  have hSide_card : Fintype.card (SideV D 2 (BlockToken L × Fin 1) G) = U₀ := by
    simp only [SideV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_one]
    dsimp only [U₀, G]; omega
  let eSide : SideV D 2 (BlockToken L × Fin 1) G ≃ Fin U₀ :=
    Fintype.equivOfCardEq (by rw [hSide_card, Fintype.card_fin])
  let H₀ (x y : Fin U₀) : Prop := commonBipAdj cfg (eSide.symm x) (eSide.symm y)
  -- `bipGraph H₀` is isomorphic to `commonGraph cfg` via `eSide.sumCongr eSide`.
  let eV : CommonV D 2 (BlockToken L × Fin 1) G ≃ (Fin U₀ ⊕ Fin U₀) := eSide.sumCongr eSide
  have heV_adj : ∀ u v, (bipGraph H₀).Adj (eV u) (eV v) ↔ (commonGraph cfg).Adj u v := by
    intro u v
    cases u <;> cases v <;> simp [bipGraph, commonGraph, H₀, eV, Equiv.symm_apply_apply]
  refine ⟨H₀, ?_, ?_⟩
  · -- Part 1: Deterministic lower bound `i(H₀) ≥ U₀ / 6`.
    intro I hI
    let I' : Finset (CommonV D 2 (BlockToken L × Fin 1) G) := I.map eV.symm.toEmbedding
    have hI'_max : Maximal (fun t : Finset _ => (commonGraph cfg).IsIndepSet (t : Set _)) I' := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv hadj
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
        have hne' : u' ≠ v' := fun h => huv (by rw [h])
        exact hI.1 hu' hv' hne' (by simpa [eV] using (heV_adj (eV.symm u') (eV.symm v')).mpr hadj)
      · intro t ht hsub x hx
        have hte : (bipGraph H₀).IsIndepSet ((t.map eV.toEmbedding : Finset _) : Set _) := by
          intro u hu v hv huv hadj
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
          exact ht hu' hv' (fun h => huv (by rw [h])) ((heV_adj u' v').mp hadj)
        have hIsub : I ⊆ t.map eV.toEmbedding := by
          intro y hy
          exact Finset.mem_map.mpr ⟨eV.symm y, hsub (Finset.mem_map.mpr ⟨y, hy, rfl⟩), eV.apply_symm_apply y⟩
        have hxI : eV x ∈ I := hI.2 hte hIsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        exact Finset.mem_map.mpr ⟨eV x, hxI, eV.symm_apply_apply x⟩
    have hcell_i : ∀ m (c : Fin D) (S : Finset (Fin 2 ⊕ Fin 2)),
        Maximal (fun t : Finset (Fin 2 ⊕ Fin 2) => (cellGraph cfg m c).IsIndepSet (t : Set _)) S →
        2 ≤ S.card := by
      intro m c S hS
      -- In `cellGraph cfg m c`, `Adj (inl u₁) (inr u₂) ↔ u₁ = u₂`, so for each `u : Fin 2`,
      -- at least one of `inl u` or `inr u` must belong to `S`.
      have hcov : ∀ u : Fin 2, Sum.inl u ∈ S ∨ Sum.inr u ∈ S := by
        intro u
        by_contra hneither
        push Not at hneither
        have hins : (cellGraph cfg m c).IsIndepSet ((insert (Sum.inl u) S : Finset _) : Set _) := by
          intro x hx y hy hxy hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          have hno : ∀ w ∈ S, ¬ (cellGraph cfg m c).Adj (Sum.inl u) w := by
            intro w hw hwu
            cases w with
            | inl _ => exact hwu
            | inr v =>
              have huv : u = v := hwu.2
              subst huv; exact hneither.2 hw
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact hxy rfl
          · exact hno y hy hadj
          · exact hno x hx hadj.symm
          · exact hS.1 hx hy hxy hadj
        exact hneither.1 (hS.2 hins (Finset.subset_insert _ S) (Finset.mem_insert_self _ S))
      let pick (u : Fin 2) : Fin 2 ⊕ Fin 2 := if Sum.inl u ∈ S then Sum.inl u else Sum.inr u
      have hsub : (Finset.univ : Finset (Fin 2)).image pick ⊆ S := by
        intro x hx; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        dsimp only [pick]; split_ifs with h
        · exact h
        · exact (hcov u).resolve_left h
      have hinj : Function.Injective pick := by
        intro u₁ u₂ heq
        dsimp only [pick] at heq
        by_cases h1 : Sum.inl u₁ ∈ S <;> by_cases h2 : Sum.inl u₂ ∈ S <;> simp [h1, h2] at heq
        · exact heq
        · exact heq
      calc 2 = ((Finset.univ : Finset (Fin 2)).image pick).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ S.card := Finset.card_le_card hsub
    have hge := commonGraph_maxIndep_card_ge cfg (le_refl 2) hcell_i
      (fun _ Spos Sneg _ _ _ _ hnc => blockCopy_size_criterion hL40 box Spos Sneg hnc) hI'_max
    have hcard_eq : I'.card = I.card := Finset.card_map _
    rw [hcard_eq] at hge
    have : U₀ / 6 ≤ min G (2 * (D - 3 * D / 4)) := by dsimp [U₀]; omega
    exact le_trans this hge
  · -- Part 2: Probabilistic witness bound under `p₀ = 1 / 2^60`.
    set p₀ : ℝ := 1 / (2 ^ 60 : ℝ)
    have hp0 : 0 ≤ p₀ := by positivity
    have hp1 : p₀ ≤ 1 := by dsimp [p₀]; norm_num
    -- Re-index the Bernoulli pair `(ML, MR)` on `Fin U₀` to a single Bernoulli set `S` on `CommonV`.
    rw [bernoulli_pair_eq_sum_type]
    have hreindex :
        ∑ S : Finset (Fin U₀ ⊕ Fin U₀), bernoulliWeight p₀ S *
          (if HasBipWitness H₀ (Finset.univ.filter (fun a => Sum.inl a ∈ S))
              (Finset.univ.filter (fun a => Sum.inr a ∈ S)) then (0 : ℝ) else 1) =
        ∑ S : Finset (CommonV D 2 (BlockToken L × Fin 1) G), bernoulliWeight p₀ S *
          (if ∃ I : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
              Maximal (fun t : Finset _ => (commonGraph cfg).IsIndepSet (t : Set _)) I ∧
              (∀ v ∈ I, v ∉ S) ∧
              (∃ x, Sum.inl x ∈ I) ∧ (∃ y, Sum.inr y ∈ I)
           then (0 : ℝ) else 1) := by
      let eFin : Finset (CommonV D 2 (BlockToken L × Fin 1) G) ≃ Finset (Fin U₀ ⊕ Fin U₀) :=
        { toFun := fun S => S.map eV.toEmbedding
          invFun := fun S => S.map eV.symm.toEmbedding
          left_inv := fun S => by ext x; simp
          right_inv := fun S => by ext x; simp }
      symm
      refine Fintype.sum_equiv eFin _ _ fun S => ?_
      have hw : bernoulliWeight p₀ S = bernoulliWeight p₀ (eFin S) := by
        unfold bernoulliWeight
        simp only [eFin, Equiv.coe_fn_mk, Finset.card_map, Fintype.card_congr eV]
      rw [hw]
      congr 1
      have hiff : (∃ I : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
            Maximal (fun t : Finset _ => (commonGraph cfg).IsIndepSet (t : Set _)) I ∧
            (∀ v ∈ I, v ∉ S) ∧ (∃ x, Sum.inl x ∈ I) ∧ (∃ y, Sum.inr y ∈ I)) ↔
          HasBipWitness H₀ (Finset.univ.filter (fun a => Sum.inl a ∈ eFin S))
            (Finset.univ.filter (fun a => Sum.inr a ∈ eFin S)) := by
        constructor
        · rintro ⟨I, hImax, hIavoid, ⟨x, hx⟩, ⟨y, hy⟩⟩
          refine ⟨I.map eV.toEmbedding, ?_, ?_, ?_, ⟨eSide x, Finset.mem_map.mpr ⟨Sum.inl x, hx, rfl⟩⟩,
            ⟨eSide y, Finset.mem_map.mpr ⟨Sum.inr y, hy, rfl⟩⟩⟩
          · refine ⟨?_, ?_⟩
            · intro u hu v hv huv hadj
              obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
              obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
              exact hImax.1 hu' hv' (fun h => huv (by rw [h])) ((heV_adj u' v').mp hadj)
            · intro t ht hsub u hu
              have hte : (commonGraph cfg).IsIndepSet ((t.map eV.symm.toEmbedding : Finset _) : Set _) := by
                intro a ha b hb hab hadj
                obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
                obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
                exact ht ha' hb' (fun h => hab (by rw [h]))
                  (by simpa [eV] using (heV_adj (eV.symm a') (eV.symm b')).mpr hadj)
              have hsub' : I ⊆ t.map eV.symm.toEmbedding := fun a ha =>
                Finset.mem_map.mpr ⟨eV a, hsub (Finset.mem_map.mpr ⟨a, ha, rfl⟩), eV.symm_apply_apply a⟩
              have hu' : eV.symm u ∈ I := hImax.2 hte hsub' (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
              exact Finset.mem_map.mpr ⟨eV.symm u, hu', eV.apply_symm_apply u⟩
          · intro a ha hmem
            have haS : Sum.inl a ∈ eFin S := (Finset.mem_filter.mp ha).2
            obtain ⟨v, hvI, hv_eq⟩ := Finset.mem_map.mp hmem
            obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp haS
            have : v = w := eV.injective (hv_eq.trans hw_eq.symm)
            exact hIavoid v hvI (this ▸ hwS)
          · intro a ha hmem
            have haS : Sum.inr a ∈ eFin S := (Finset.mem_filter.mp ha).2
            obtain ⟨v, hvI, hv_eq⟩ := Finset.mem_map.mp hmem
            obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp haS
            have : v = w := eV.injective (hv_eq.trans hw_eq.symm)
            exact hIavoid v hvI (this ▸ hwS)
        · rintro ⟨I, hImax, hML, hMR, ⟨x, hx⟩, ⟨y, hy⟩⟩
          refine ⟨I.map eV.symm.toEmbedding, ?_, ?_,
            ⟨eSide.symm x, Finset.mem_map.mpr ⟨Sum.inl x, hx, rfl⟩⟩,
            ⟨eSide.symm y, Finset.mem_map.mpr ⟨Sum.inr y, hy, rfl⟩⟩⟩
          · refine ⟨?_, ?_⟩
            · intro u hu v hv huv hadj
              obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
              obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
              exact hImax.1 hu' hv' (fun h => huv (by rw [h]))
                (by simpa [eV] using (heV_adj (eV.symm u') (eV.symm v')).mpr hadj)
            · intro t ht hsub u hu
              have hte : (bipGraph H₀).IsIndepSet ((t.map eV.toEmbedding : Finset _) : Set _) := by
                intro a ha b hb hab hadj
                obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
                obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
                exact ht ha' hb' (fun h => hab (by rw [h])) ((heV_adj a' b').mp hadj)
              have hsub' : I ⊆ t.map eV.toEmbedding := fun a ha =>
                Finset.mem_map.mpr ⟨eV.symm a, hsub (Finset.mem_map.mpr ⟨a, ha, rfl⟩), eV.apply_symm_apply a⟩
              have hu' : eV u ∈ I := hImax.2 hte hsub' (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
              exact Finset.mem_map.mpr ⟨eV u, hu', eV.symm_apply_apply u⟩
          · intro v hvI hvS
            obtain ⟨u, huI, rfl⟩ := Finset.mem_map.mp hvI
            have huS : u ∈ eFin S := Finset.mem_map.mpr ⟨eV.symm u, hvS, eV.apply_symm_apply u⟩
            cases u with
            | inl a => exact hML a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, huS⟩) huI
            | inr a => exact hMR a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, huS⟩) huI
      exact if_congr hiff rfl rfl
    rw [hreindex]
    -- Define the two bad events on `S : Finset (CommonV ...)`:
    -- (1) `ManyCellFail S`: at least `blockM L 0 / 64` cells `c : Fin D` have any of their 4 vertices in `S`.
    -- (2) `BadBlkSys S`: `¬ blockSystemGood` where token `τ` is available iff neither `(τ, 0)` vertex is in `S`.
    let CellMarked (S : Finset (CommonV D 2 (BlockToken L × Fin 1) G)) (c : Fin D) : Prop :=
      Sum.inl (Sum.inl (c, ⟨0, by omega⟩)) ∈ S ∨ Sum.inl (Sum.inl (c, ⟨1, by omega⟩)) ∈ S ∨
      Sum.inr (Sum.inl (c, ⟨0, by omega⟩)) ∈ S ∨ Sum.inr (Sum.inl (c, ⟨1, by omega⟩)) ∈ S
    let ManyCellFail (S : Finset (CommonV D 2 (BlockToken L × Fin 1) G)) : Prop :=
      blockM L 0 / 64 ≤ (Finset.univ.filter (CellMarked S)).card
    let TokAvail (S : Finset (CommonV D 2 (BlockToken L × Fin 1) G))
        (j : Fin (blockMaxLevel L + 1)) (k : Fin (blockQ L j.1)) (t : Fin (blockR j.1)) : Prop :=
      Sum.inl (Sum.inr (Sum.inl (⟨j, k, t⟩, ⟨0, Nat.zero_lt_one⟩))) ∉ S ∧
      Sum.inr (Sum.inr (Sum.inl (⟨j, k, t⟩, ⟨0, Nat.zero_lt_one⟩))) ∉ S
    let BadBlkSys (S : Finset (CommonV D 2 (BlockToken L × Fin 1) G)) : Prop :=
      ¬ blockSystemGood (L := L) (TokAvail S)
    -- Step A: If `¬ ManyCellFail S` and `¬ BadBlkSys S`, then an unmarked witness exists via `commonGraph_witness_of_cover`!
    have hgood_gives_witness : ∀ S, ¬ ManyCellFail S → ¬ BadBlkSys S →
        ∃ I : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
          Maximal (fun t : Finset _ => (commonGraph cfg).IsIndepSet (t : Set _)) I ∧
          (∀ v ∈ I, v ∉ S) ∧ (∃ x, Sum.inl x ∈ I) ∧ (∃ y, Sum.inr y ∈ I) := by
      intro S hnotCell hnotBlk
      have hcell_lt : (Finset.univ.filter (CellMarked S)).card < blockM L 0 / 64 := by
        dsimp only [ManyCellFail] at hnotCell; omega
      have hblkgood : blockSystemGood (TokAvail S) := by
        dsimp only [BadBlkSys] at hnotBlk; exact not_not.mp hnotBlk
      -- Form nonempty request set `F` of size `≤ blockM L 0 / 64`.
      let F0 := Finset.univ.filter (CellMarked S)
      let F : Finset (Fin D) := if F0.Nonempty then F0 else {⟨0, by positivity⟩}
      have hF_ne : F.Nonempty := by
        dsimp only [F]; split_ifs with h; exact h; exact Finset.singleton_nonempty _
      have hF_le : F.card ≤ blockM L 0 / 64 := by
        dsimp only [F]; split_ifs with h
        · exact le_of_lt hcell_lt
        · rw [Finset.card_singleton]
          have hm0 : 2 ^ 34 ≤ blockM L 0 := by
            unfold blockM blockA blockD
            have h1 : 64 * (0 + 1) ^ 2 * 2 ^ (24 + 0) = 2 ^ 30 := by norm_num
            rw [h1]
            exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by
              have : 2 ^ 34 * 2 ^ 30 = 2 ^ 64 := by rw [← pow_add]
              rw [this]; exact Nat.pow_le_pow_right (by omega) hL)
          omega
      have hF0_sub : F0 ⊆ F := by
        dsimp only [F]; split_ifs with h
        · exact subset_rfl
        · rw [Finset.not_nonempty_iff_eq_empty.mp h]; exact Finset.empty_subset _
      obtain ⟨C₀, hC₀_ne, hC₀_avail, hC₀_nc, hF_cov⟩ :=
        blockSystem_cover hL40 box hbox (TokAvail S) hblkgood F hF_ne hF_le
      let C : Finset (BlockToken L × Fin 1) := C₀.image (fun τ => (τ, ⟨0, Nat.zero_lt_one⟩))
      let W (c : Fin D) : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl ⟨0, by omega⟩, Sum.inr ⟨1, by omega⟩}
      refine commonGraph_witness_of_cover cfg ⟨0, Nat.zero_lt_one⟩ S C
        (hC₀_ne.image _) (fun _ _ => rfl) ?_ ?_ W ?_ ?_ ?_ ?_
      · -- Pairwise non-conflicting
        intro s₁ hs1 s₂ hs2 hconf
        obtain ⟨τ₁, hτ1, rfl⟩ := Finset.mem_image.mp hs1
        obtain ⟨τ₂, hτ2, rfl⟩ := Finset.mem_image.mp hs2
        rcases hconf with ⟨hne, ⟨heq, hbox_eq⟩ | hnd⟩
        · have hτne : τ₁ ≠ τ₂ := fun h => hne (by rw [h])
          exact (hC₀_nc τ₁ hτ1 τ₂ hτ2 hτne).2 heq hbox_eq
        · have hτne : τ₁ ≠ τ₂ := fun h => hne (by rw [h])
          exact hnd (hC₀_nc τ₁ hτ1 τ₂ hτ2 hτne).1
      · -- Both signs of `s ∈ C` unmarked
        intro s hs
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hs
        exact hC₀_avail τ hτ
      · -- `W c` is maximal independent in `cellGraph cfg 0 c`
        intro c _
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy hadj
          simp only [W, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hxy rfl
          · have : (0 : ℕ) = 1 := congrArg Fin.val hadj.2; omega
          · have : (0 : ℕ) = 1 := congrArg Fin.val hadj.2; omega
          · exact hxy rfl
        · intro t ht hsub x hx
          by_contra hnot
          have h0 : Sum.inl (⟨0, by omega⟩ : Fin 2) ∈ t := hsub (by simp [W])
          have h1 : Sum.inr (⟨1, by omega⟩ : Fin 2) ∈ t := hsub (by simp [W])
          rcases x with ⟨u, hu⟩ | ⟨u, hu⟩
          · interval_cases u
            · exact hnot (by simp [W])
            · exact ht hx h1 (by simp) ⟨rfl, rfl⟩
          · interval_cases u
            · exact ht h0 hx (by simp) ⟨rfl, rfl⟩
            · exact hnot (by simp [W])
      · -- `W c` meets both sides
        intro c _
        exact ⟨⟨⟨0, by omega⟩, by simp [W]⟩, ⟨⟨1, by omega⟩, by simp [W]⟩⟩
      · -- `W c` is unmarked when `c ∉ C.biUnion selSupp`
        intro c hc_uncov
        have hc_notF0 : c ∉ F0 := fun hcF0 => by
          have hcF : c ∈ F := hF0_sub hcF0
          obtain ⟨τ, hτ, hcτ⟩ := Finset.mem_biUnion.mp (hF_cov hcF)
          exact hc_uncov (Finset.mem_biUnion.mpr ⟨(τ, ⟨0, Nat.zero_lt_one⟩), Finset.mem_image_of_mem _ hτ, hcτ⟩)
        have hnm : ¬ CellMarked S c := fun hm => hc_notF0 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hm⟩)
        dsimp only [CellMarked] at hnm; push Not at hnm
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h
          · cases h; exact hnm.1
          · exact (Sum.inl_ne_inr h).elim
        · simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h | h
          · exact (Sum.inr_ne_inl h).elim
          · cases h; exact hnm.2.2.2
      · -- Every unchosen selector either conflicts with `C` or has an uncovered cell in its support
        intro s _ hs_notC
        by_cases hhit : ∃ s' ∈ C, ¬ Disjoint (cfg.selSupp s) (cfg.selSupp s')
        · obtain ⟨s', hs', hnd⟩ := hhit
          have hne : s ≠ s' := fun h => hs_notC (h ▸ hs')
          exact Or.inl ⟨s', hs', ⟨hne, Or.inr hnd⟩, ⟨hne.symm, Or.inr fun hd => hnd hd.symm⟩⟩
        · push Not at hhit
          obtain ⟨c, hc⟩ := blockCells_nonempty hL40 (Nat.lt_succ_iff.mp s.1.1.2) s.1.2.1
          refine Or.inr ⟨c, hc, fun hmem => ?_⟩
          obtain ⟨s', hs', hcs'⟩ := Finset.mem_biUnion.mp hmem
          exact Finset.disjoint_left.mp (hhit s' hs') hc hcs'
    -- Step B: Split the failure sum into `ManyCellFail` + `BadBlkSys`.
    have hsplit : ∑ S : Finset (CommonV D 2 (BlockToken L × Fin 1) G), bernoulliWeight p₀ S *
        (if ∃ I : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
            Maximal (fun t : Finset _ => (commonGraph cfg).IsIndepSet (t : Set _)) I ∧
            (∀ v ∈ I, v ∉ S) ∧ (∃ x, Sum.inl x ∈ I) ∧ (∃ y, Sum.inr y ∈ I)
         then (0 : ℝ) else 1) ≤
        (∑ S : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
          bernoulliWeight p₀ S * (if ManyCellFail S then (1 : ℝ) else 0)) +
        (∑ S : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
          bernoulliWeight p₀ S * (if BadBlkSys S then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      have hw := bernoulliWeight_nonneg hp0 hp1 S
      by_cases h1 : ManyCellFail S
      · by_cases h2 : BadBlkSys S
        · split_ifs <;> linarith
        · split_ifs <;> linarith
      · by_cases h2 : BadBlkSys S
        · split_ifs <;> linarith
        · simp only [hgood_gives_witness S h1 h2, h1, h2, ↓reduceIte]; ring_nf; linarith
    -- Step C: Bound `Pr(ManyCellFail) ≤ exp(-D / 2^38)`.
    have hcell_prob : ∑ S : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
        bernoulliWeight p₀ S * (if ManyCellFail S then (1 : ℝ) else 0) ≤
        Real.exp (-(D : ℝ) / (2 ^ 38 : ℝ)) := by
      let cellEmb : (Fin D × Fin 4) ↪ CommonV D 2 (BlockToken L × Fin 1) G :=
        ⟨fun p =>
          match p.2.val with
          | 0 => Sum.inl (Sum.inl (p.1, ⟨0, by omega⟩))
          | 1 => Sum.inl (Sum.inl (p.1, ⟨1, by omega⟩))
          | 2 => Sum.inr (Sum.inl (p.1, ⟨0, by omega⟩))
          | _ => Sum.inr (Sum.inl (p.1, ⟨1, by omega⟩)),
        fun ⟨c₁, ⟨k₁, hk1⟩⟩ ⟨c₂, ⟨k₂, hk2⟩⟩ heq => by
          interval_cases k₁ <;> interval_cases k₂ <;> simp at heq <;> exact Prod.ext heq rfl⟩
      have hmarg := bernoulli_marginal_prod_eq p₀ cellEmb (fun f =>
        if blockM L 0 / 64 ≤ (Finset.univ.filter (fun c : Fin D =>
          ∃ k : Fin 4, f (c, k) = true)).card then (1 : ℝ) else 0)
      have hEq_ind : ∀ S : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
          (if ManyCellFail S then (1 : ℝ) else 0) =
          (if blockM L 0 / 64 ≤ (Finset.univ.filter (fun c : Fin D =>
            ∃ k : Fin 4, decide (cellEmb (c, k) ∈ S) = true)).card then (1 : ℝ) else 0) := by
        intro S; congr 1
        have hfeq : Finset.univ.filter (CellMarked S) =
            Finset.univ.filter (fun c : Fin D => ∃ k : Fin 4, decide (cellEmb (c, k) ∈ S) = true) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, CellMarked]
          constructor
          · rintro (h | h | h | h)
            · exact ⟨⟨0, by omega⟩, by simpa [cellEmb] using h⟩
            · exact ⟨⟨1, by omega⟩, by simpa [cellEmb] using h⟩
            · exact ⟨⟨2, by omega⟩, by simpa [cellEmb] using h⟩
            · exact ⟨⟨3, by omega⟩, by simpa [cellEmb] using h⟩
          · rintro ⟨⟨k, hk⟩, h⟩
            interval_cases k
            · exact Or.inl (by simpa [cellEmb] using h)
            · exact Or.inr (Or.inl (by simpa [cellEmb] using h))
            · exact Or.inr (Or.inr (Or.inl (by simpa [cellEmb] using h)))
            · exact Or.inr (Or.inr (Or.inr (by simpa [cellEmb] using h)))
        dsimp only [ManyCellFail]; rw [hfeq]
      simp_rw [hEq_ind, hmarg]
      -- Re-group `(Fin D × Fin 4 → Bool) ≃ (Fin D → (Fin 4 → Bool))` and apply `indep_prod_bad_count_le`.
      let curE : (Fin D × Fin 4 → Bool) ≃ (Fin D → (Fin 4 → Bool)) := Equiv.curry (Fin D) (Fin 4) Bool
      have hcur : ∑ f : Fin D × Fin 4 → Bool, (∏ p : Fin D × Fin 4, bernBool p₀ (f p)) *
          (if blockM L 0 / 64 ≤ (Finset.univ.filter (fun c : Fin D => ∃ k : Fin 4, f (c, k) = true)).card
           then (1 : ℝ) else 0) =
          ∑ g ∈ Finset.univ.filter (fun g : Fin D → (Fin 4 → Bool) =>
            blockM L 0 / 64 ≤ (Finset.univ.filter (fun c : Fin D => ∃ k : Fin 4, g c k = true)).card),
            ∏ c : Fin D, ∏ k : Fin 4, bernBool p₀ (g c k) := by
        rw [Finset.sum_filter]
        refine Fintype.sum_equiv curE _ _ fun f => ?_
        have hp_eq : ∏ p : Fin D × Fin 4, bernBool p₀ (f p) =
            ∏ c : Fin D, ∏ k : Fin 4, bernBool p₀ (f (c, k)) := Fintype.prod_prod_type _
        rw [hp_eq]; simp only [curE, Equiv.curry_apply, Function.curry_apply]; split_ifs <;> ring
      rw [hcur]
      have hW_nn : ∀ (c : Fin D) (v : Fin 4 → Bool), 0 ≤ ∏ k : Fin 4, bernBool p₀ (v k) :=
        fun _ v => Finset.prod_nonneg fun k _ => bernBool_nonneg hp0 hp1 (v k)
      have hW_sum : ∀ c : Fin D, ∑ v : Fin 4 → Bool, ∏ k : Fin 4, bernBool p₀ (v k) = 1 :=
        fun _ => by rw [← Fintype.prod_sum]; simp [bernBool]
      have hbad1 : ∀ c : Fin D,
          ∑ v ∈ Finset.univ.filter (fun v : Fin 4 → Bool => ∃ k : Fin 4, v k = true),
            ∏ k : Fin 4, bernBool p₀ (v k) ≤ 4 * p₀ := by
        intro c
        -- Complement is `v = fun _ => false`, with weight `(1 - p₀)^4 ≥ 1 - 4*p₀`.
        have hcomp : ∑ v ∈ Finset.univ.filter (fun v : Fin 4 → Bool => ∃ k : Fin 4, v k = true),
            ∏ k : Fin 4, bernBool p₀ (v k) = 1 - (1 - p₀) ^ 4 := by
          have h1 : (Finset.univ.filter (fun v : Fin 4 → Bool => ∃ k : Fin 4, v k = true)) ∪
              {fun _ : Fin 4 => false} = Finset.univ := by
            ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, iff_true]
            by_cases h : ∃ k : Fin 4, v k = true
            · exact Or.inl h
            · right; push Not at h; funext k; cases hk : v k; rfl; exact (h k hk).elim
          have hdisj : Disjoint (Finset.univ.filter (fun v : Fin 4 → Bool => ∃ k : Fin 4, v k = true))
              {fun _ : Fin 4 => false} := by
            rw [Finset.disjoint_singleton_right]; simp
          have hsum1 := hW_sum c
          rw [← h1, Finset.sum_union hdisj, Finset.sum_singleton] at hsum1
          have hfalse : ∏ _k : Fin 4, bernBool p₀ false = (1 - p₀) ^ 4 := by
            simp [bernBool]
          linarith
        rw [hcomp]
        have hbern : 1 - 4 * p₀ ≤ (1 - p₀) ^ 4 := by
          have h1 : (1 - p₀) ^ 4 - (1 - 4 * p₀) = p₀ ^ 2 * ((p₀ - 2) ^ 2 + 2) := by ring
          have h2 : 0 ≤ p₀ ^ 2 * ((p₀ - 2) ^ 2 + 2) := by positivity
          linarith
        linarith
      have htail := indep_prod_bad_count_le (fun (_ : Fin D) (v : Fin 4 → Bool) => ∏ k : Fin 4, bernBool p₀ (v k))
        hW_nn hW_sum (fun _ v => ∃ k : Fin 4, v k = true) (by positivity) hbad1 (blockM L 0 / 64)
      simp only [Fintype.card_fin] at htail
      -- Bound `choose D k * (4 * p₀)^k ≤ exp(-D / 2^38)` where `k = blockM L 0 / 64 ≥ D / 2^37`.
      set k := blockM L 0 / 64
      have hk_ge : D / 2 ^ 37 ≤ k := by
        dsimp only [k]; unfold blockM blockA blockD
        have h1 : 64 * (0 + 1) ^ 2 * 2 ^ (24 + 0) = 2 ^ 30 := by norm_num
        rw [h1, Nat.div_div_eq_div_mul]
        have h2 : 2 ^ 30 * 64 = 2 ^ 36 := by norm_num
        rw [h2]
        exact Nat.div_le_div_left (by norm_num) (by positivity)
      have hk_pos : 1 ≤ k := by
        have hD37 : 2 ^ 37 ≤ D := Nat.pow_le_pow_right (by omega) (by omega)
        have : 1 ≤ D / 2 ^ 37 := Nat.div_pos hD37 (by positivity)
        omega
      have hk_geR : (D : ℝ) / (2 ^ 37 : ℝ) ≤ (k : ℝ) := by
        have hdvd : 2 ^ 37 ∣ D := Nat.pow_dvd_pow 2 (by omega)
        have hmul : (D / 2 ^ 37) * 2 ^ 37 = D := Nat.div_mul_cancel hdvd
        have : ((D / 2 ^ 37 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        have heq : ((D / 2 ^ 37 : ℕ) : ℝ) = (D : ℝ) / (2 ^ 37 : ℝ) := by
          rw [eq_div_iff (by positivity)]; exact_mod_cast hmul
        linarith
      have hbase : 3 * (D : ℝ) / (k : ℝ) * (4 * p₀) ≤ Real.exp (-1) := by
        have h1 : 3 * (D : ℝ) / (k : ℝ) ≤ 3 * 2 ^ 37 := by
          rw [div_le_iff₀ (by exact_mod_cast hk_pos)]; linarith
        have h2 : 3 * (D : ℝ) / (k : ℝ) * (4 * p₀) ≤ 12 / (2 ^ 23 : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 4 * p₀ by positivity)
          have heq : (3 * (2 : ℝ) ^ 37) * (4 * p₀) = 12 / (2 ^ 23 : ℝ) := by
            dsimp [p₀]
            rw [show (60 : ℕ) = 37 + 23 by rfl, pow_add]; field_simp; ring
          linarith
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hinv : (3 : ℝ)⁻¹ ≤ Real.exp (-1) := by
          rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 1) he3
        linarith [show (12 / (2 ^ 23 : ℝ)) ≤ (3 : ℝ)⁻¹ by norm_num]
      calc ∑ g ∈ Finset.univ.filter (fun g : Fin D → (Fin 4 → Bool) =>
              k ≤ (Finset.univ.filter (fun c : Fin D => ∃ k : Fin 4, g c k = true)).card),
            ∏ c : Fin D, ∏ k : Fin 4, bernBool p₀ (g c k)
          ≤ (Nat.choose D k : ℝ) * (4 * p₀) ^ k := htail
        _ ≤ (3 * (D : ℝ) / (k : ℝ)) ^ k * (4 * p₀) ^ k :=
            mul_le_mul_of_nonneg_right (choose_le_three_mul_div_pow D k hk_pos) (by positivity)
        _ = (3 * (D : ℝ) / (k : ℝ) * (4 * p₀)) ^ k := (mul_pow _ _ k).symm
        _ ≤ (Real.exp (-1)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
        _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(D : ℝ) / (2 ^ 38 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    -- Step D: Bound `Pr(BadBlkSys) ≤ exp(-D / (2^24 * L^4))` via `lemma4_blockSystem_fail_prob_le`.
    have hblk_prob : ∑ S : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
        bernoulliWeight p₀ S * (if BadBlkSys S then (1 : ℝ) else 0) ≤
        Real.exp (-(D : ℝ) / (2 ^ 24 * (L : ℝ) ^ 4)) := by
      let tokEmb : (BlockToken L × Fin 2) ↪ CommonV D 2 (BlockToken L × Fin 1) G :=
        ⟨fun p =>
          match p.2.val with
          | 0 => Sum.inl (Sum.inr (Sum.inl (p.1, ⟨0, Nat.zero_lt_one⟩)))
          | _ => Sum.inr (Sum.inr (Sum.inl (p.1, ⟨0, Nat.zero_lt_one⟩))),
        fun ⟨τ₁, ⟨k₁, hk1⟩⟩ ⟨τ₂, ⟨k₂, hk2⟩⟩ heq => by
          interval_cases k₁ <;> interval_cases k₂ <;> simp at heq <;> exact Prod.ext heq rfl⟩
      have hmarg := bernoulli_marginal_prod_eq p₀ tokEmb (fun f =>
        if ¬ blockSystemGood (L := L) (fun j k t =>
          f (⟨j, k, t⟩, ⟨0, by omega⟩) = false ∧ f (⟨j, k, t⟩, ⟨1, by omega⟩) = false)
        then (1 : ℝ) else 0)
      have hEq_ind : ∀ S : Finset (CommonV D 2 (BlockToken L × Fin 1) G),
          (if BadBlkSys S then (1 : ℝ) else 0) =
          (if ¬ blockSystemGood (L := L) (fun j k t =>
            decide (tokEmb (⟨j, k, t⟩, ⟨0, by omega⟩) ∈ S) = false ∧
            decide (tokEmb (⟨j, k, t⟩, ⟨1, by omega⟩) ∈ S) = false) then (1 : ℝ) else 0) := by
        intro S; congr 1
        dsimp only [BadBlkSys, TokAvail, tokEmb]
        simp only [decide_eq_false_iff_not]; rfl
      simp_rw [hEq_ind, hmarg]
      let curE : (BlockToken L × Fin 2 → Bool) ≃ (BlockToken L → (Fin 2 → Bool)) :=
        Equiv.curry (BlockToken L) (Fin 2) Bool
      have hcur : ∑ f : BlockToken L × Fin 2 → Bool, (∏ p, bernBool p₀ (f p)) *
          (if ¬ blockSystemGood (L := L) (fun j k t =>
            f (⟨j, k, t⟩, ⟨0, by omega⟩) = false ∧ f (⟨j, k, t⟩, ⟨1, by omega⟩) = false)
           then (1 : ℝ) else 0) =
          ∑ g ∈ Finset.univ.filter (fun g : BlockToken L → (Fin 2 → Bool) =>
            ¬ blockSystemGood (L := L) (fun j k t =>
              ¬ ¬ (g ⟨j, k, t⟩ ⟨0, by omega⟩ = false ∧ g ⟨j, k, t⟩ ⟨1, by omega⟩ = false))),
            ∏ τ : BlockToken L, ∏ k : Fin 2, bernBool p₀ (g τ k) := by
        rw [Finset.sum_filter]
        refine Fintype.sum_equiv curE _ _ fun f => ?_
        have hp_eq : ∏ p : BlockToken L × Fin 2, bernBool p₀ (f p) =
            ∏ τ : BlockToken L, ∏ k : Fin 2, bernBool p₀ (f (τ, k)) := Fintype.prod_prod_type _
        rw [hp_eq]; simp only [curE, Equiv.curry_apply, Function.curry_apply, not_not]; split_ifs <;> ring
      rw [hcur]
      have hW_nn : ∀ (τ : BlockToken L) (v : Fin 2 → Bool), 0 ≤ ∏ k : Fin 2, bernBool p₀ (v k) :=
        fun _ v => Finset.prod_nonneg fun k _ => bernBool_nonneg hp0 hp1 (v k)
      have hW_sum : ∀ τ : BlockToken L, ∑ v : Fin 2 → Bool, ∏ k : Fin 2, bernBool p₀ (v k) = 1 :=
        fun _ => by rw [← Fintype.prod_sum]; simp [bernBool]
      have hunavail : ∀ τ : BlockToken L,
          ∑ v ∈ Finset.univ.filter (fun v : Fin 2 → Bool => ¬ (v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = false)),
            ∏ k : Fin 2, bernBool p₀ (v k) ≤ (2 * p₀) ^ 1 := by
        intro τ
        have hcomp : ∑ v ∈ Finset.univ.filter (fun v : Fin 2 → Bool => ¬ (v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = false)),
            ∏ k : Fin 2, bernBool p₀ (v k) = 1 - (1 - p₀) ^ 2 := by
          have h1 : Finset.univ.filter (fun v : Fin 2 → Bool => ¬ (v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = false)) ∪
              {fun _ : Fin 2 => false} = Finset.univ := by
            ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, iff_true]
            by_cases h : v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = false
            · right; funext ⟨k, hk⟩; interval_cases k; exact h.1; exact h.2
            · exact Or.inl h
          have hdisj : Disjoint (Finset.univ.filter (fun v : Fin 2 → Bool => ¬ (v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = false)))
              {fun _ : Fin 2 => false} := by
            rw [Finset.disjoint_singleton_right]; simp
          have hsum1 := hW_sum τ
          rw [← h1, Finset.sum_union hdisj, Finset.sum_singleton] at hsum1
          have hfalse : ∏ _k : Fin 2, bernBool p₀ false = (1 - p₀) ^ 2 := by simp [bernBool]
          linarith
        rw [hcomp, pow_one]
        have hsq : 1 - (1 - p₀) ^ 2 = 2 * p₀ - p₀ ^ 2 := by ring
        have hnn : 0 ≤ p₀ ^ 2 := sq_nonneg p₀
        linarith
      have hlem4 := lemma4_blockSystem_fail_prob_le (L := L) (h := 1) hL (le_refl 1)
        (fun (_ : BlockToken L) (v : Fin 2 → Bool) => ∏ k : Fin 2, bernBool p₀ (v k)) hW_nn hW_sum
        (fun _ v => ¬ (v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = false))
        hp0 (le_refl p₀) hunavail
      simpa [D] using hlem4
    -- Step E: Combine `exp(-D/2^38) + exp(-D/(2^24*L^4)) ≤ exp(-U₀ / (2^26 * L^4))`.
    have hU0_eq : (U₀ : ℝ) = 3 * (D : ℝ) := by dsimp [U₀]; push_cast; ring
    have hL64R : (64 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hexp_cmp1 : Real.exp (-(D : ℝ) / (2 ^ 38 : ℝ)) ≤
        (1 / 2 : ℝ) * Real.exp (-(U₀ : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4)) := by
      have h2exp : (2 : ℝ) ≤ Real.exp ((D : ℝ) / (2 ^ 39 : ℝ)) := by
        have hD_ge : (2 ^ 64 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Nat.pow_le_pow_right (by omega) hL : 2 ^ 64 ≤ D)
        have : (1 : ℝ) ≤ (D : ℝ) / (2 ^ 39 : ℝ) := by linarith
        linarith [Real.add_one_le_exp ((D : ℝ) / (2 ^ 39 : ℝ))]
      have hL4_ge : (2 ^ 24 : ℝ) ≤ (L : ℝ) ^ 4 := by
        have hnat : 2 ^ 24 ≤ L ^ 4 := by
          calc 2 ^ 24 = 64 ^ 4 := by norm_num
            _ ≤ L ^ 4 := Nat.pow_le_pow_left hL 4
        exact_mod_cast hnat
      have hgap : (U₀ : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4) + (D : ℝ) / (2 ^ 39 : ℝ) ≤ (D : ℝ) / (2 ^ 38 : ℝ) := by
        rw [hU0_eq]
        have h1 : 3 * (D : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4) ≤ 3 * (D : ℝ) / (2 ^ 26 * 2 ^ 24) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have h2 : 3 * (D : ℝ) / (2 ^ 26 * 2 ^ 24) + (D : ℝ) / (2 ^ 39 : ℝ) ≤ (D : ℝ) / (2 ^ 38 : ℝ) := by
          have : (0 : ℝ) ≤ (D : ℝ) := by positivity
          linarith
        linarith
      have hmul : 2 * Real.exp (-(D : ℝ) / (2 ^ 38 : ℝ)) ≤ Real.exp (-(U₀ : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4)) := by
        calc 2 * Real.exp (-(D : ℝ) / (2 ^ 38 : ℝ))
            ≤ Real.exp ((D : ℝ) / (2 ^ 39 : ℝ)) * Real.exp (-(D : ℝ) / (2 ^ 38 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2exp (le_of_lt (Real.exp_pos _))
          _ = Real.exp ((D : ℝ) / (2 ^ 39 : ℝ) - (D : ℝ) / (2 ^ 38 : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-(U₀ : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      linarith
    have hexp_cmp2 : Real.exp (-(D : ℝ) / (2 ^ 24 * (L : ℝ) ^ 4)) ≤
        (1 / 2 : ℝ) * Real.exp (-(U₀ : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4)) := by
      have hD_gap : (1 : ℝ) ≤ (D : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4) := by
        have hL4 : L ^ 4 ≤ 2 ^ (L - 26) := by
          have hind : ∀ n : ℕ, 64 ≤ n → n ^ 4 ≤ 2 ^ (n - 26) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              have hpow : 2 ^ (m + 1 - 26) = 2 * 2 ^ (m - 26) := by
                rw [show m + 1 - 26 = (m - 26) + 1 by omega, pow_succ, mul_comm]
              have h4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
                have hm1 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
                have hm2 : m ≤ m ^ 3 := le_trans (by omega : m ≤ m * 1) (by
                  have : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
                  calc m * 1 ≤ m * (m * m) := Nat.mul_le_mul_left m this
                    _ = m ^ 3 := by ring)
                have hm3 : m ^ 2 ≤ m ^ 3 := by
                  calc m ^ 2 = m ^ 2 * 1 := by ring
                    _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ (by omega)
                    _ = m ^ 3 := by ring
                have h15 : 15 * m ^ 3 ≤ m ^ 4 := by
                  calc 15 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
                    _ = m ^ 4 := by ring
                have hexp : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
                omega
              omega
          exact hind L hL
        have hL4R : (L : ℝ) ^ 4 ≤ (2 ^ (L - 26) : ℝ) := by exact_mod_cast hL4
        have hDeq_nat : D = 2 ^ (L - 26) * 2 ^ 26 := by
          change 2 ^ L = 2 ^ (L - 26) * 2 ^ 26
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hDeq : (D : ℝ) = (2 ^ (L - 26) : ℝ) * 2 ^ 26 := by
          exact_mod_cast hDeq_nat
        rw [one_le_div (by positivity)]; linarith
      have h2exp : (2 : ℝ) ≤ Real.exp ((D : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4)) := by
        linarith [Real.add_one_le_exp ((D : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4))]
      have hmul : 2 * Real.exp (-(D : ℝ) / (2 ^ 24 * (L : ℝ) ^ 4)) ≤
          Real.exp (-(U₀ : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4)) := by
        calc 2 * Real.exp (-(D : ℝ) / (2 ^ 24 * (L : ℝ) ^ 4))
            ≤ Real.exp ((D : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4)) * Real.exp (-(D : ℝ) / (2 ^ 24 * (L : ℝ) ^ 4)) :=
              mul_le_mul_of_nonneg_right h2exp (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-(U₀ : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4)) := by
              rw [← Real.exp_add, hU0_eq]; congr 1; ring
      linarith
    linarith [hsplit, hcell_prob, hblk_prob, hexp_cmp1, hexp_cmp2]



/-! ## Section 9: Random Permutation Placement Engine (Section 9 of Paper) -/

lemma hasBipWitness_anti {U : ℕ} {H : Fin U → Fin U → Prop} {S₁ T₁ S₂ T₂ : Finset (Fin U)}
    (h1 : S₁ ⊆ T₁) (h2 : S₂ ⊆ T₂) (hw : HasBipWitness H T₁ T₂) : HasBipWitness H S₁ S₂ := by
  rcases hw with ⟨I, hImax, hML, hMR, hL, hR⟩
  exact ⟨I, hImax, fun x hx => hML x (h1 hx), fun y hy => hMR y (h2 hy), hL, hR⟩

lemma exists_of_sum_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {c : ℝ}
    (hsum : ∑ ω : Ω, f ω ≤ (Fintype.card Ω : ℝ) * c) :
    ∃ ω : Ω, f ω ≤ c := by
  by_contra hall
  push Not at hall
  have hgt : (Fintype.card Ω : ℝ) * c < ∑ ω : Ω, f ω := by
    calc (Fintype.card Ω : ℝ) * c
        = ∑ _ω : Ω, c := by simp
      _ < ∑ ω : Ω, f ω := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hall ω
  linarith

/-- Placed bipartite adjacency on `(Fin T × Fin U)` from induced matchings `(posGrp, negGrp)`
and per-cell permutation pairs `π : Fin M → Fin D → Perm (Fin U) × Perm (Fin U)`. -/
def placedEdgeAdj {T U M D : ℕ} (posGrp negGrp : Fin M → Fin D → Fin T)
    (H : Fin U → Fin U → Prop)
    (π : Fin M → Fin D → Equiv.Perm (Fin U) × Equiv.Perm (Fin U))
    (p q : Fin T × Fin U) : Prop :=
  ∃ m : Fin M, ∃ c : Fin D,
    posGrp m c = p.1 ∧ negGrp m c = q.1 ∧ H ((π m c).1 p.2) ((π m c).2 q.2)

lemma placedEdgeAdj_induced {T U M D : ℕ} (posGrp negGrp : Fin M → Fin D → Fin T)
    (hinduced : ∀ m₁ m₂ c₁ c₂ c₃,
      posGrp m₁ c₁ = posGrp m₂ c₂ → negGrp m₁ c₃ = negGrp m₂ c₂ →
      m₁ = m₂ ∧ c₁ = c₂ ∧ c₃ = c₂)
    (H : Fin U → Fin U → Prop)
    (π : Fin M → Fin D → Equiv.Perm (Fin U) × Equiv.Perm (Fin U))
    (m : Fin M) (c₁ c₂ : Fin D) (u₁ u₂ : Fin U) (hne : c₁ ≠ c₂) :
    ¬ placedEdgeAdj posGrp negGrp H π (posGrp m c₁, u₁) (negGrp m c₂, u₂) := by
  rintro ⟨m', c', h1, h2, _⟩
  have ⟨_, hc1, hc2⟩ := hinduced m m' c₁ c' c₂ h1.symm h2.symm
  exact hne (hc1.trans hc2.symm)

lemma placedCellGraph_adj_iff {T U M D G : ℕ} {Sel : Type}
    (cfg : CommonGraphData T U M D Sel G)
    (hinduced : ∀ m₁ m₂ c₁ c₂ c₃,
      cfg.posGrp m₁ c₁ = cfg.posGrp m₂ c₂ → cfg.negGrp m₁ c₃ = cfg.negGrp m₂ c₂ →
      m₁ = m₂ ∧ c₁ = c₂ ∧ c₃ = c₂)
    (H : Fin U → Fin U → Prop)
    (π : Fin M → Fin D → Equiv.Perm (Fin U) × Equiv.Perm (Fin U))
    (hedge : cfg.edgeAdj = placedEdgeAdj cfg.posGrp cfg.negGrp H π)
    (m : Fin M) (c : Fin D) (u v : Fin U ⊕ Fin U) :
    (cellGraph cfg m c).Adj u v ↔
      (bipGraph H).Adj (((π m c).1.sumCongr (π m c).2) u) (((π m c).1.sumCongr (π m c).2) v) := by
  have h1 : ∀ u₁ u₂ : Fin U,
      cfg.edgeAdj (cfg.posGrp m c, u₁) (cfg.negGrp m c, u₂) ↔ H ((π m c).1 u₁) ((π m c).2 u₂) := by
    intro u₁ u₂
    rw [hedge]
    constructor
    · rintro ⟨m', c', hp, hn, hH⟩
      have ⟨hm, hc, _⟩ := hinduced m m' c c' c hp.symm hn.symm
      subst hm; subst hc; exact hH
    · intro hH; exact ⟨m, c, rfl, rfl, hH⟩
  cases u <;> cases v <;> simp [cellGraph, bipGraph, h1]

lemma placedCellGraph_maxIndep_card_ge {T U M D G a : ℕ} {Sel : Type}
    (cfg : CommonGraphData T U M D Sel G)
    (hinduced : ∀ m₁ m₂ c₁ c₂ c₃,
      cfg.posGrp m₁ c₁ = cfg.posGrp m₂ c₂ → cfg.negGrp m₁ c₃ = cfg.negGrp m₂ c₂ →
      m₁ = m₂ ∧ c₁ = c₂ ∧ c₃ = c₂)
    (H : Fin U → Fin U → Prop)
    (hH_i : ∀ I : Finset (Fin U ⊕ Fin U),
      Maximal (fun t : Finset _ => (bipGraph H).IsIndepSet (t : Set _)) I → a ≤ I.card)
    (π : Fin M → Fin D → Equiv.Perm (Fin U) × Equiv.Perm (Fin U))
    (hedge : cfg.edgeAdj = placedEdgeAdj cfg.posGrp cfg.negGrp H π)
    (m : Fin M) (c : Fin D) (S : Finset (Fin U ⊕ Fin U))
    (hS : Maximal (fun t : Finset _ => (cellGraph cfg m c).IsIndepSet (t : Set _)) S) :
    a ≤ S.card := by
  let e : (Fin U ⊕ Fin U) ≃ (Fin U ⊕ Fin U) := (π m c).1.sumCongr (π m c).2
  have hadj : ∀ u v, (cellGraph cfg m c).Adj u v ↔ (bipGraph H).Adj (e u) (e v) :=
    placedCellGraph_adj_iff cfg hinduced H π hedge m c
  have hSe : Maximal (fun t : Finset _ => (bipGraph H).IsIndepSet (t : Set _)) (S.map e.toEmbedding) := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv hadj'
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact hS.1 hu' hv' (fun h => huv (by rw [h])) ((hadj u' v').mpr hadj')
    · intro t ht hsub u hu
      have hte : (cellGraph cfg m c).IsIndepSet ((t.map e.symm.toEmbedding : Finset _) : Set _) := by
        intro x hx y hy hxy hadj'
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
        exact ht hx' hy' (fun h => hxy (by rw [h])) (by simpa [e] using (hadj (e.symm x') (e.symm y')).mp hadj')
      have hsub' : S ⊆ t.map e.symm.toEmbedding := fun x hx =>
        Finset.mem_map.mpr ⟨e x, hsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩), e.symm_apply_apply x⟩
      have hu' : e.symm u ∈ S := hS.2 hte hsub' (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
      exact Finset.mem_map.mpr ⟨e.symm u, hu', e.apply_symm_apply u⟩
  have hge := hH_i (S.map e.toEmbedding) hSe
  rwa [Finset.card_map] at hge

open Classical in
lemma placedCellGraph_witness_of_hasBipWitness {T U M D G : ℕ} {Sel : Type}
    [DecidableEq Sel]
    (cfg : CommonGraphData T U M D Sel G)
    (hinduced : ∀ m₁ m₂ c₁ c₂ c₃,
      cfg.posGrp m₁ c₁ = cfg.posGrp m₂ c₂ → cfg.negGrp m₁ c₃ = cfg.negGrp m₂ c₂ →
      m₁ = m₂ ∧ c₁ = c₂ ∧ c₃ = c₂)
    (H : Fin U → Fin U → Prop)
    (π : Fin M → Fin D → Equiv.Perm (Fin U) × Equiv.Perm (Fin U))
    (hedge : cfg.edgeAdj = placedEdgeAdj cfg.posGrp cfg.negGrp H π)
    (S : Finset (CommonV T U Sel G)) (m : Fin M) (c : Fin D)
    (hw : HasBipWitness H
      ((Finset.univ.filter (fun u : Fin U => Sum.inl (Sum.inl (cfg.posGrp m c, u)) ∈ S)).image (π m c).1)
      ((Finset.univ.filter (fun u : Fin U => Sum.inr (Sum.inl (cfg.negGrp m c, u)) ∈ S)).image (π m c).2)) :
    ∃ W : Finset (Fin U ⊕ Fin U),
      Maximal (fun t : Finset _ => (cellGraph cfg m c).IsIndepSet (t : Set _)) W ∧
      ((∃ u : Fin U, Sum.inl u ∈ W) ∧ (∃ u : Fin U, Sum.inr u ∈ W)) ∧
      ((∀ u : Fin U, Sum.inl u ∈ W → Sum.inl (Sum.inl (cfg.posGrp m c, u)) ∉ S) ∧
       (∀ u : Fin U, Sum.inr u ∈ W → Sum.inr (Sum.inl (cfg.negGrp m c, u)) ∉ S)) := by
  classical
  let e : (Fin U ⊕ Fin U) ≃ (Fin U ⊕ Fin U) := (π m c).1.sumCongr (π m c).2
  have hadj : ∀ u v, (cellGraph cfg m c).Adj u v ↔ (bipGraph H).Adj (e u) (e v) :=
    placedCellGraph_adj_iff cfg hinduced H π hedge m c
  rcases hw with ⟨I, hImax, hML, hMR, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
  refine ⟨I.map e.symm.toEmbedding, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro u hu v hv huv hadj'
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact hImax.1 hu' hv' (fun h => huv (by rw [h])) (by simpa [e] using (hadj (e.symm u') (e.symm v')).mp hadj')
    · intro t ht hsub u hu
      have hte : (bipGraph H).IsIndepSet ((t.map e.toEmbedding : Finset _) : Set _) := by
        intro x hx y hy hxy hadj'
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
        exact ht hx' hy' (fun h => hxy (by rw [h])) ((hadj x' y').mpr hadj')
      have hsub' : I ⊆ t.map e.toEmbedding := fun x hx =>
        Finset.mem_map.mpr ⟨e.symm x, hsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩), e.apply_symm_apply x⟩
      have hu' : e u ∈ I := hImax.2 hte hsub' (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
      exact Finset.mem_map.mpr ⟨e u, hu', e.symm_apply_apply u⟩
  · exact ⟨⟨(π m c).1.symm x₀, Finset.mem_map.mpr ⟨Sum.inl x₀, hx₀, rfl⟩⟩,
           ⟨(π m c).2.symm y₀, Finset.mem_map.mpr ⟨Sum.inr y₀, hy₀, rfl⟩⟩⟩
  · refine ⟨fun u hu huS => ?_, fun u hu huS => ?_⟩
    · obtain ⟨v, hvI, hveq⟩ := Finset.mem_map.mp hu
      have hv : v = Sum.inl ((π m c).1 u) := by
        have := congrArg e hveq; simpa [e] using this
      rw [hv] at hvI
      exact hML ((π m c).1 u) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩)) hvI
    · obtain ⟨v, hvI, hveq⟩ := Finset.mem_map.mp hu
      have hv : v = Sum.inr ((π m c).2 u) := by
        have := congrArg e hveq; simpa [e] using this
      rw [hv] at hvI
      exact hMR ((π m c).2 u) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩)) hvI

open Classical in
/-- Section 9 Multi-Mode Placement Failure Bound (Equation (11) of Paper):
For fixed marks `(ML, MR)` on the `T` groups having at most `k_cell` heavy groups in total,
over independent uniform placements `π : Fin M → Fin D → Perm (Fin U) × Perm (Fin U)`,
the fraction of placements for which EVERY mode `m ∈ GoodModes` has at least `2 * k_cell`
failed cells is at most `((2 : ℝ)^D * (2 * B)^k_cell) ^ GoodModes.card`. -/
theorem section9_multi_mode_placement_fail_prob_le {T U M D : ℕ}
    (posGrp negGrp : Fin M → Fin D → Fin T)
    (hpos_inj : ∀ m, Function.Injective (posGrp m))
    (hneg_inj : ∀ m, Function.Injective (negGrp m))
    (H : Fin U → Fin U → Prop)
    {p B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmu : 16 ≤ p * (U : ℝ)) (hB0 : 0 ≤ B)
    (hBern : ∑ S₁ : Finset (Fin U), ∑ S₂ : Finset (Fin U),
      bernoulliWeight p S₁ * bernoulliWeight p S₂ * (if HasBipWitness H S₁ S₂ then (0 : ℝ) else 1) ≤ B)
    (ML MR : Fin T → Finset (Fin U)) (k_cell : ℕ)
    (hheavy : (Finset.univ.filter (fun g : Fin T => p * (U : ℝ) / 2 < ((ML g).card : ℝ))).card +
              (Finset.univ.filter (fun g : Fin T => p * (U : ℝ) / 2 < ((MR g).card : ℝ))).card ≤ k_cell)
    (GoodModes : Finset (Fin M)) :
    let Ω_cell := Equiv.Perm (Fin U) × Equiv.Perm (Fin U)
    ((Finset.univ.filter (fun π : Fin M → Fin D → Ω_cell =>
        ∀ m ∈ GoodModes, 2 * k_cell ≤ (Finset.univ.filter (fun c : Fin D =>
          ¬ HasBipWitness H ((ML (posGrp m c)).image (π m c).1)
                            ((MR (negGrp m c)).image (π m c).2))).card)).card : ℝ) /
      (Fintype.card (Fin M → Fin D → Ω_cell) : ℝ) ≤
      ((2 : ℝ) ^ D * (2 * B) ^ k_cell) ^ GoodModes.card := by
  classical
  dsimp only
  let Ω_cell := Equiv.Perm (Fin U) × Equiv.Perm (Fin U)
  let HeavyL : Finset (Fin T) := Finset.univ.filter (fun g : Fin T => p * (U : ℝ) / 2 < ((ML g).card : ℝ))
  let HeavyR : Finset (Fin T) := Finset.univ.filter (fun g : Fin T => p * (U : ℝ) / 2 < ((MR g).card : ℝ))
  have hΩc_pos : (0 : ℝ) < (Fintype.card Ω_cell : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω_cell)
  let w_cell : Ω_cell → ℝ := fun _ => (1 : ℝ) / (Fintype.card Ω_cell : ℝ)
  have hwc_nn : ∀ x : Ω_cell, 0 ≤ w_cell x := fun _ => by dsimp [w_cell]; positivity
  have hwc_sum : ∑ x : Ω_cell, w_cell x = 1 := by
    simp [w_cell, Finset.sum_const, nsmul_eq_mul, ne_of_gt hΩc_pos]
  let W_mode : (Fin D → Ω_cell) → ℝ := fun g => ∏ c : Fin D, w_cell (g c)
  have hWm_nn : ∀ g : Fin D → Ω_cell, 0 ≤ W_mode g := fun g => Finset.prod_nonneg fun c _ => hwc_nn (g c)
  have hWm_sum : ∑ g : Fin D → Ω_cell, W_mode g = 1 := by
    dsimp [W_mode]; rw [← Fintype.prod_sum]; simp [hwc_sum]
  -- Convert Bernoulli hypothesis to `if ¬ HasBipWitness then 1 else 0`.
  have hBern' : ∑ S₁ : Finset (Fin U), ∑ S₂ : Finset (Fin U),
      bernoulliWeight p S₁ * bernoulliWeight p S₂ * (if ¬ HasBipWitness H S₁ S₂ then (1 : ℝ) else 0) ≤ B := by
    refine le_trans (le_of_eq ?_) hBern
    refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
    by_cases h : HasBipWitness H S₁ S₂ <;> simp [h]
  -- Per-mode failure bound:
  let ModeFail (m : Fin M) (g : Fin D → Ω_cell) : Prop :=
    2 * k_cell ≤ (Finset.univ.filter (fun c : Fin D =>
      ¬ HasBipWitness H ((ML (posGrp m c)).image (g c).1)
                        ((MR (negGrp m c)).image (g c).2))).card
  have hmode_le : ∀ m : Fin M,
      ∑ g ∈ Finset.univ.filter (ModeFail m), W_mode g ≤ (2 : ℝ) ^ D * (2 * B) ^ k_cell := by
    intro m
    let LightC : Finset (Fin D) :=
      Finset.univ.filter (fun c : Fin D => posGrp m c ∉ HeavyL ∧ negGrp m c ∉ HeavyR)
    have hnonlight_le : (Finset.univ \ LightC).card ≤ k_cell := by
      let BadL := Finset.univ.filter (fun c : Fin D => posGrp m c ∈ HeavyL)
      let BadR := Finset.univ.filter (fun c : Fin D => negGrp m c ∈ HeavyR)
      have hsub : Finset.univ \ LightC ⊆ BadL ∪ BadR := by
        intro c hc
        have hnot : ¬ (posGrp m c ∉ HeavyL ∧ negGrp m c ∉ HeavyR) := by
          intro h; exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
        rw [not_and_or, not_not, not_not] at hnot
        rcases hnot with hL | hR
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hL⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hR⟩)
      have hBL : BadL.card ≤ HeavyL.card := by
        calc BadL.card = (BadL.image (posGrp m)).card := (Finset.card_image_of_injective _ (hpos_inj m)).symm
          _ ≤ HeavyL.card := Finset.card_le_card fun g hg => by
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hg; exact (Finset.mem_filter.mp hc).2
      have hBR : BadR.card ≤ HeavyR.card := by
        calc BadR.card = (BadR.image (negGrp m)).card := (Finset.card_image_of_injective _ (hneg_inj m)).symm
          _ ≤ HeavyR.card := Finset.card_le_card fun g hg => by
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hg; exact (Finset.mem_filter.mp hc).2
      calc (Finset.univ \ LightC).card ≤ (BadL ∪ BadR).card := Finset.card_le_card hsub
        _ ≤ BadL.card + BadR.card := Finset.card_union_le _ _
        _ ≤ HeavyL.card + HeavyR.card := Nat.add_le_add hBL hBR
        _ ≤ k_cell := hheavy
    let BadCell (c : Fin D) (x : Ω_cell) : Prop :=
      c ∈ LightC ∧ ¬ HasBipWitness H ((ML (posGrp m c)).image x.1) ((MR (negGrp m c)).image x.2)
    have hcell_le : ∀ c : Fin D, ∑ x ∈ Finset.univ.filter (BadCell c), w_cell x ≤ 2 * B := by
      intro c
      by_cases hc : c ∈ LightC
      · have ⟨hLnot, hRnot⟩ := (Finset.mem_filter.mp hc).2
        have hML_le : ((ML (posGrp m c)).card : ℝ) ≤ p * (U : ℝ) / 2 := by
          by_contra hgt; push Not at hgt
          exact hLnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        have hMR_le : ((MR (negGrp m c)).card : ℝ) ≤ p * (U : ℝ) / 2 := by
          by_contra hgt; push Not at hgt
          exact hRnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        have hperm := perm_placement_fail_prob_le hp0 hp1 hmu
          (fun S₁ S₂ => ¬ HasBipWitness H S₁ S₂)
          (fun S₁ T₁ S₂ T₂ h1 h2 hnot hw => hnot (hasBipWitness_anti h1 h2 hw))
          hBern' (ML (posGrp m c)) (MR (negGrp m c)) hML_le hMR_le
        have hsum_eq : ∑ x ∈ Finset.univ.filter (BadCell c), w_cell x =
            (∑ x : Ω_cell, if ¬ HasBipWitness H ((ML (posGrp m c)).image x.1)
              ((MR (negGrp m c)).image x.2) then (1 : ℝ) else 0) / (Fintype.card Ω_cell : ℝ) := by
          rw [Finset.sum_filter, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [hc, true_and, w_cell]
          split_ifs <;> ring
        rw [hsum_eq]; exact hperm
      · have hemp : Finset.univ.filter (BadCell c) = ∅ := by
          ext x; simp [BadCell, hc]
        rw [hemp, Finset.sum_empty]; linarith
    have hsub_fail : Finset.univ.filter (ModeFail m) ⊆
        Finset.univ.filter (fun g : Fin D → Ω_cell =>
          k_cell ≤ (Finset.univ.filter (fun c : Fin D => BadCell c (g c))).card) := by
      intro g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
      have h2k : 2 * k_cell ≤ (Finset.univ.filter (fun c : Fin D =>
          ¬ HasBipWitness H ((ML (posGrp m c)).image (g c).1)
                            ((MR (negGrp m c)).image (g c).2))).card := (Finset.mem_filter.mp hg).2
      have hsub_c : Finset.univ.filter (fun c : Fin D =>
            ¬ HasBipWitness H ((ML (posGrp m c)).image (g c).1)
                              ((MR (negGrp m c)).image (g c).2)) ⊆
          Finset.univ.filter (fun c : Fin D => BadCell c (g c)) ∪ (Finset.univ \ LightC) := by
        intro c hc
        by_cases hcl : c ∈ LightC
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcl, (Finset.mem_filter.mp hc).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcl⟩)
      have hcard_le := le_trans (Finset.card_le_card hsub_c) (Finset.card_union_le _ _)
      omega
    have hind := indep_prod_bad_count_le (fun (_ : Fin D) => w_cell) (fun _ => hwc_nn) (fun _ => hwc_sum)
      BadCell (by positivity : 0 ≤ 2 * B) hcell_le k_cell
    rw [Fintype.card_fin] at hind
    have hch : (Nat.choose D k_cell : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast Nat.choose_le_two_pow D k_cell
    calc ∑ g ∈ Finset.univ.filter (ModeFail m), W_mode g
        ≤ ∑ g ∈ Finset.univ.filter (fun g : Fin D → Ω_cell =>
            k_cell ≤ (Finset.univ.filter (fun c : Fin D => BadCell c (g c))).card), W_mode g :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fail (fun g _ _ => hWm_nn g)
      _ ≤ (Nat.choose D k_cell : ℝ) * (2 * B) ^ k_cell := hind
      _ ≤ (2 : ℝ) ^ D * (2 * B) ^ k_cell := mul_le_mul_of_nonneg_right hch (by positivity)
  -- Product over independent modes in `GoodModes`:
  have hprod_eq : ∀ π : Fin M → Fin D → Ω_cell,
      ∏ m : Fin M, W_mode (π m) = (1 : ℝ) / (Fintype.card (Fin M → Fin D → Ω_cell) : ℝ) := by
    intro π
    simp only [W_mode, w_cell, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
               Fintype.card_fun, Nat.cast_pow, one_div, inv_pow, ← pow_mul]
  have hLHS : ((Finset.univ.filter (fun π : Fin M → Fin D → Ω_cell =>
        ∀ m ∈ GoodModes, ModeFail m (π m))).card : ℝ) /
      (Fintype.card (Fin M → Fin D → Ω_cell) : ℝ) =
      ∑ π ∈ Finset.univ.filter (fun π : Fin M → Fin D → Ω_cell =>
        ∀ m ∈ GoodModes, ModeFail m (π m)), (∏ m : Fin M, W_mode (π m)) := by
    simp_rw [hprod_eq, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hLHS]
  rw [show (∑ π ∈ Finset.univ.filter (fun π : Fin M → Fin D → Ω_cell => ∀ m ∈ GoodModes, ModeFail m (π m)),
      ∏ m : Fin M, W_mode (π m)) =
      ∏ m ∈ GoodModes, (∑ g ∈ Finset.univ.filter (ModeFail m), W_mode g) from by
    convert indep_prod_all_bad_eq (fun (_ : Fin M) => W_mode) (fun _ => hWm_sum) ModeFail GoodModes]
  have hprod_le : ∀ s : Finset (Fin M),
      ∏ m ∈ s, (∑ g ∈ Finset.univ.filter (ModeFail m), W_mode g) ≤
      ∏ _m ∈ s, ((2 : ℝ) ^ D * (2 * B) ^ k_cell) := by
    intro s
    refine Finset.induction_on s (by simp) (fun a s ha ih => ?_)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hmode_le a) ih
      (Finset.prod_nonneg fun m _ => Finset.sum_nonneg fun g _ => hWm_nn g) (by positivity)
  calc ∏ m ∈ GoodModes, (∑ g ∈ Finset.univ.filter (ModeFail m), W_mode g)
      ≤ ∏ _m ∈ GoodModes, ((2 : ℝ) ^ D * (2 * B) ^ k_cell) := hprod_le GoodModes
    _ = ((2 : ℝ) ^ D * (2 * B) ^ k_cell) ^ GoodModes.card := Finset.prod_const _


end Erdos611Stage12Bridge

end
