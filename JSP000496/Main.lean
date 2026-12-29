import Mathlib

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

/-! ## Section 10–11: Stage 0 → Stage 1 Theorem (`stage1_graph_exists_of_stage0`) -/

/-- Exact Stage 1 parameters determined by `L : ℕ`. -/
def stage1R (L : ℕ) : ℕ := 12 * Nat.clog 2 L
def stage1M (L : ℕ) : ℕ := 2 ^ stage1R L
def stage1P (L : ℕ) : ℕ := 4 * (stage1R L) ^ 2
def stage1K (L : ℕ) : ℕ := Nat.clog 2 ((stage1P L) ^ (16 * stage1R L))
def stage1T (L : ℕ) : ℕ := 2 ^ stage1K L
def stage1D (L : ℕ) : ℕ := stage1T L / 16
def stage1LD (L : ℕ) : ℕ := stage1K L - 4

lemma stage1_param_arith {L : ℕ} (hL : 2 ^ 16 ≤ L) :
    Even (stage1R L) ∧
    192 ≤ stage1R L ∧
    124 ≤ stage1LD L ∧
    stage1D L = 2 ^ stage1LD L ∧
    stage1T L = 16 * stage1D L ∧
    stage1K L ≤ 384 * (Nat.clog 2 L) ^ 2 ∧
    L ^ 12 ≤ stage1M L := by
  have hclog16 : 16 ≤ Nat.clog 2 L := by
    have := Nat.clog_mono_right 2 hL
    have h16 : Nat.clog 2 (2 ^ 16) = 16 := Nat.clog_pow 2 16 (by omega)
    omega
  have hR_even : Even (stage1R L) := ⟨6 * Nat.clog 2 L, by unfold stage1R; ring⟩
  have hR_ge : 192 ≤ stage1R L := by unfold stage1R; omega
  have hK_ge : 128 ≤ stage1K L := by
    unfold stage1K stage1P
    have h1 : 2 ^ 128 ≤ (4 * (stage1R L) ^ 2) ^ (16 * stage1R L) := by
      have hP16 : 2 ^ 4 ≤ 4 * (stage1R L) ^ 2 := by nlinarith
      calc 2 ^ 128 = (2 ^ 4) ^ 32 := by norm_num
        _ ≤ (2 ^ 4) ^ (16 * stage1R L) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (4 * (stage1R L) ^ 2) ^ (16 * stage1R L) := Nat.pow_le_pow_left hP16 _
    have h2 := Nat.clog_mono_right 2 h1
    rwa [Nat.clog_pow 2 128 (by omega)] at h2
  have hLD_ge : 124 ≤ stage1LD L := by unfold stage1LD; omega
  have hD_eq : stage1D L = 2 ^ stage1LD L := by
    unfold stage1D stage1T stage1LD
    have hpow : 2 ^ stage1K L = 2 ^ (stage1K L - 4) * 16 := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by decide
      rw [h16, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, Nat.mul_div_cancel _ (by omega)]
  have hT_eq : stage1T L = 16 * stage1D L := by
    rw [hD_eq]; unfold stage1T stage1LD
    have h16 : (16 : ℕ) = 2 ^ 4 := by decide
    rw [h16, ← pow_add, Nat.add_sub_of_le (by omega)]
  -- `576 * c^2 ≤ 2^(2*c)` for all `c ≥ 16`:
  have h576 : ∀ c : ℕ, 16 ≤ c → 576 * c ^ 2 ≤ 2 ^ (2 * c) := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hsq : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
      have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      nlinarith
  have hK_le : stage1K L ≤ 384 * (Nat.clog 2 L) ^ 2 := by
    unfold stage1K stage1P stage1R
    set c := Nat.clog 2 L
    have hP_le : 4 * (12 * c) ^ 2 ≤ 2 ^ (2 * c) := by
      have : 4 * (12 * c) ^ 2 = 576 * c ^ 2 := by ring
      rw [this]; exact h576 c hclog16
    have hpow_le : (4 * (12 * c) ^ 2) ^ (16 * (12 * c)) ≤ 2 ^ (384 * c ^ 2) := by
      calc (4 * (12 * c) ^ 2) ^ (16 * (12 * c))
          ≤ (2 ^ (2 * c)) ^ (16 * (12 * c)) := Nat.pow_le_pow_left hP_le _
        _ = 2 ^ (2 * c * (16 * (12 * c))) := (pow_mul 2 _ _).symm
        _ = 2 ^ (384 * c ^ 2) := by congr 1; ring
    have h2 := Nat.clog_mono_right 2 hpow_le
    rwa [Nat.clog_pow 2 (384 * c ^ 2) (by omega)] at h2
  have hM_ge : L ^ 12 ≤ stage1M L := by
    unfold stage1M stage1R
    have h1 : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by omega) L
    calc L ^ 12 ≤ (2 ^ Nat.clog 2 L) ^ 12 := Nat.pow_le_pow_left h1 12
      _ = 2 ^ (12 * Nat.clog 2 L) := by rw [← pow_mul, mul_comm]
  exact ⟨hR_even, hR_ge, hLD_ge, hD_eq, hT_eq, hK_le, hM_ge⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
open Classical in
/-- Stage 0 → Stage 1 Theorem (Sections 10–11 of Paper):
Given any Stage 0 base graph `H₀` on `Fin U₀` (`U₀ = 3 * 2^L₀`) satisfying the exact conclusion
of `stage0_base_graph_exists` (with `L / 2 ≤ L₀ ≤ L` and `2^24 ≤ L`), there exists a fixed
bipartite graph `H₁` on `Fin U₁` (`U₁ = 4 * stage1T L * U₀`) such that:
1. Every maximal independent set of `bipGraph H₁` has size `≥ U₁ / 2048`.
2. Under independent `p₁ = 1 / 2^120` Bernoulli marking of `ML, MR ⊆ Fin U₁`,
   `Pr[¬ HasBipWitness H₁ ML MR] ≤ Real.exp (-(U₁ : ℝ) / (2^110 * (stage1LD L : ℝ)^4))`. -/
theorem stage1_graph_exists_of_stage0 {L₀ L : ℕ} (hL : 2 ^ 24 ≤ L)
    (hL₀_ge : L / 2 ≤ L₀) (hL₀_le : L₀ ≤ L)
    (H₀ : Fin (3 * 2 ^ L₀) → Fin (3 * 2 ^ L₀) → Prop)
    (hH₀_i : ∀ I : Finset (Fin (3 * 2 ^ L₀) ⊕ Fin (3 * 2 ^ L₀)),
      Maximal (fun t : Finset _ => (bipGraph H₀).IsIndepSet (t : Set _)) I →
      (3 * 2 ^ L₀) / 6 ≤ I.card)
    (hH₀_prob : ∑ ML : Finset (Fin (3 * 2 ^ L₀)), ∑ MR : Finset (Fin (3 * 2 ^ L₀)),
      bernoulliWeight (1 / (2 ^ 60 : ℝ)) ML * bernoulliWeight (1 / (2 ^ 60 : ℝ)) MR *
      (if HasBipWitness H₀ ML MR then (0 : ℝ) else 1) ≤
      Real.exp (-((3 * 2 ^ L₀ : ℕ) : ℝ) / (2 ^ 26 * (L₀ : ℝ) ^ 4))) :
    let U₀ := 3 * 2 ^ L₀
    let U₁ := 4 * stage1T L * U₀
    ∃ H₁ : Fin U₁ → Fin U₁ → Prop,
      (∀ I : Finset (Fin U₁ ⊕ Fin U₁),
        Maximal (fun t : Finset _ => (bipGraph H₁).IsIndepSet (t : Set _)) I →
        U₁ / 2048 ≤ I.card) ∧
      (∑ ML : Finset (Fin U₁), ∑ MR : Finset (Fin U₁),
        bernoulliWeight (1 / (2 ^ 120 : ℝ)) ML * bernoulliWeight (1 / (2 ^ 120 : ℝ)) MR *
        (if HasBipWitness H₁ ML MR then (0 : ℝ) else 1)) ≤
        Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (stage1LD L : ℝ) ^ 4)) := by
  classical
  dsimp only
  let U₀ := 3 * 2 ^ L₀
  set r₁ := stage1R L
  set M₁ := stage1M L
  set T₁ := stage1T L
  set D₁ := stage1D L
  set L_D1 := stage1LD L
  set U₁ := 4 * T₁ * U₀
  have hL16 : 2 ^ 16 ≤ L := le_trans (by norm_num) hL
  have ⟨hR_even, hR_ge, hLD_ge, hD_eq, hT_eq, hK_le, hM_ge⟩ := stage1_param_arith hL16
  change 124 ≤ L_D1 at hLD_ge
  change D₁ = 2 ^ L_D1 at hD_eq
  change T₁ = 16 * D₁ at hT_eq
  have hL₀64 : 64 ≤ L₀ := by omega
  have hLD40 : 40 ≤ L_D1 := by omega
  have hLD64 : 64 ≤ L_D1 := by omega
  -- Key size comparison: `r₁ ≤ L / 4`, so `M₁ = 2^r₁ ≤ 2^(L/4) ≤ 2^(L₀/2) ≪ U₀`.
  have hclog_le : Nat.clog 2 L ≤ L / 64 := by
    have hind : ∀ n : ℕ, 1024 ≤ n → n ≤ 2 ^ (n / 64) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        by_cases hmod : (m + 1) % 64 = 0
        · have hdiv : (m + 1) / 64 = m / 64 + 1 := by omega
          rw [hdiv, pow_succ]; omega
        · have hdiv : (m + 1) / 64 = m / 64 := by omega
          rw [hdiv]
          -- Wait: when `m` increases without `m/64` increasing, use stronger `n + 64 ≤ 2^(n/64)`!
          -- Actually prove `∀ q ≥ 16, 64 * (q + 1) ≤ 2 ^ q` directly!
          have hq : ∀ q : ℕ, 16 ≤ q → 64 * (q + 1) ≤ 2 ^ q := by
            intro q hq16
            induction q, hq16 using Nat.le_induction with
            | base => norm_num
            | succ k hk ihk =>
              rw [pow_succ]; omega
          have h1 := hq (m / 64) (by omega)
          omega
    have h1 := Nat.clog_mono_right 2 (hind L (by omega))
    rwa [Nat.clog_pow 2 (L / 64) (by omega)] at h1
  have hr1_le : r₁ ≤ L / 4 := by dsimp [r₁, stage1R]; omega
  have hM1_le_pow : M₁ ≤ 2 ^ (L₀ / 2) := by
    dsimp [M₁, stage1M]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2pow_half_le : 2 ^ (L₀ / 2) * 2 ^ (L₀ / 2) ≤ 2 ^ L₀ := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hM1_pos : 1 ≤ M₁ := Nat.one_le_pow _ _ (by omega)
  have hM1_le_U0 : 2 * M₁ ≤ U₀ := by
    have h1 : 2 ≤ 2 ^ (L₀ / 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (L₀ / 2) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [U₀]; nlinarith
  set h₁ := U₀ / M₁
  have hh1_pos : 1 ≤ h₁ := Nat.div_pos (by omega) hM1_pos
  have hh1_mul_ge : U₀ ≤ 2 * (M₁ * h₁) := by
    have hdiv := Nat.div_add_mod U₀ M₁
    have hmod := Nat.mod_lt U₀ hM1_pos
    have hle : M₁ ≤ M₁ * h₁ := Nat.le_mul_of_pos_right M₁ hh1_pos
    dsimp [h₁] at *; omega
  have hh1_mul_le : M₁ * h₁ ≤ U₀ := Nat.mul_div_le U₀ M₁
  -- Obtain induced matchings from `stripMatching_exists` and box system from `blockSystem_box_exists`.
  obtain ⟨posGrp, negGrp, hpos_inj, hneg_inj, hinduced⟩ :=
    stripMatching_exists r₁ hR_even (by omega)
  obtain ⟨box, hbox⟩ := blockSystem_box_exists hLD40
  -- Selector type `Sel₁ = Fin M₁ × BlockToken L_D1 × Fin h₁`.
  let Sel₁ := Fin M₁ × BlockToken L_D1 × Fin h₁
  have hTok_lt : Fintype.card (BlockToken L_D1) < D₁ / 32 := by
    rw [show D₁ = 2 ^ L_D1 from hD_eq]; exact card_BlockToken_lt hLD40
  have hSel1_lt : Fintype.card Sel₁ < T₁ * U₀ := by
    simp only [Sel₁, Fintype.card_prod, Fintype.card_fin]
    have h1 : M₁ * (Fintype.card (BlockToken L_D1) * h₁) = (M₁ * h₁) * Fintype.card (BlockToken L_D1) := by ring
    rw [h1]
    have hD1_le : D₁ / 32 ≤ T₁ / 512 := by omega
    have hT1_pos : 1 ≤ T₁ := Nat.one_le_two_pow
    have hU0_pos : 1 ≤ U₀ := Nat.mul_pos (by decide) Nat.one_le_two_pow
    have h2 : (M₁ * h₁) * Fintype.card (BlockToken L_D1) ≤ U₀ * (D₁ / 32) :=
      Nat.mul_le_mul hh1_mul_le (le_of_lt hTok_lt)
    have h3 : U₀ * (D₁ / 32) < T₁ * U₀ := by
      have : D₁ / 32 < T₁ := by omega
      calc U₀ * (D₁ / 32) < U₀ * T₁ := Nat.mul_lt_mul_of_pos_left this hU0_pos
        _ = T₁ * U₀ := mul_comm _ _
    exact lt_of_le_of_lt h2 h3
  set G₁ := U₁ - T₁ * U₀ - Fintype.card Sel₁
  have h4TU : U₁ = 4 * (T₁ * U₀) := by dsimp [U₁]; ring
  have h2TU : 2 * T₁ * U₀ = 2 * (T₁ * U₀) := by ring
  have hG1_ge : 2 * T₁ * U₀ ≤ G₁ := by dsimp [G₁]; omega
  have hSide_card : Fintype.card (SideV T₁ U₀ Sel₁ G₁) = U₁ := by
    simp only [SideV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    dsimp [G₁]; omega
  let eSide : SideV T₁ U₀ Sel₁ G₁ ≃ Fin U₁ :=
    Fintype.equivOfCardEq (by rw [hSide_card, Fintype.card_fin])
  let eV : CommonV T₁ U₀ Sel₁ G₁ ≃ (Fin U₁ ⊕ Fin U₁) := eSide.sumCongr eSide
  -- Equiv between `Fin D₁` and `Fin (2 ^ L_D1)`.
  let eD : Fin D₁ ≃ Fin (2 ^ L_D1) := finCongr hD_eq
  -- For each placement `π : Fin M₁ → Fin D₁ → Perm (Fin U₀) × Perm (Fin U₀)`, construct `cfg π`.
  let Ω_cell := Equiv.Perm (Fin U₀) × Equiv.Perm (Fin U₀)
  let Ω_all := Fin M₁ → Fin D₁ → Ω_cell
  let cfgOf (π : Ω_all) : CommonGraphData T₁ U₀ M₁ D₁ Sel₁ G₁ :=
    { posGrp := posGrp
      negGrp := negGrp
      posGrp_inj := hpos_inj
      negGrp_inj := hneg_inj
      edgeAdj := placedEdgeAdj posGrp negGrp H₀ π
      induced_mode := fun m c₁ c₂ u₁ u₂ hne => placedEdgeAdj_induced posGrp negGrp hinduced H₀ π m c₁ c₂ u₁ u₂ hne
      selMode := fun s => s.1
      selSupp := fun s => (blockCells L_D1 s.2.1.1.1 s.2.1.2.1).map eD.symm.toEmbedding
      selConflict := fun s₁ s₂ => blockCopyConflict box (s₁.2.1, s₁.2.2) (s₂.2.1, s₂.2.2) }
  let HOf (π : Ω_all) (x y : Fin U₁) : Prop := commonBipAdj (cfgOf π) (eSide.symm x) (eSide.symm y)
  have heV_adj : ∀ π u v, (bipGraph (HOf π)).Adj (eV u) (eV v) ↔ (commonGraph (cfgOf π)).Adj u v := by
    intro π u v; cases u <;> cases v <;> simp [bipGraph, commonGraph, HOf, eV, Equiv.symm_apply_apply]
  -- Deterministic lower bound `i(HOf π) ≥ U₁ / 2048` holds for EVERY placement `π`!
  have hdet_i : ∀ π : Ω_all, ∀ I : Finset (Fin U₁ ⊕ Fin U₁),
      Maximal (fun t : Finset _ => (bipGraph (HOf π)).IsIndepSet (t : Set _)) I →
      U₁ / 2048 ≤ I.card := by
    intro π I hI
    let I' : Finset (CommonV T₁ U₀ Sel₁ G₁) := I.map eV.symm.toEmbedding
    have hI'_max : Maximal (fun t : Finset _ => (commonGraph (cfgOf π)).IsIndepSet (t : Set _)) I' := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv hadj
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
        exact hI.1 hu' hv' (fun h => huv (by rw [h]))
          (by simpa [eV] using (heV_adj π (eV.symm u') (eV.symm v')).mpr hadj)
      · intro t ht hsub x hx
        have hte : (bipGraph (HOf π)).IsIndepSet ((t.map eV.toEmbedding : Finset _) : Set _) := by
          intro u hu v hv huv hadj
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
          exact ht hu' hv' (fun h => huv (by rw [h])) ((heV_adj π u' v').mp hadj)
        have hIsub : I ⊆ t.map eV.toEmbedding := fun y hy =>
          Finset.mem_map.mpr ⟨eV.symm y, hsub (Finset.mem_map.mpr ⟨y, hy, rfl⟩), eV.apply_symm_apply y⟩
        exact Finset.mem_map.mpr ⟨eV x, hI.2 hte hIsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩), eV.symm_apply_apply x⟩
    have hge := commonGraph_maxIndep_card_ge (cfgOf π) (Nat.div_le_self U₀ 6)
      (fun m c S hS => placedCellGraph_maxIndep_card_ge (cfgOf π) hinduced H₀ hH₀_i π rfl m c S hS)
      (fun _ Spos Sneg _ _ _ _ hnc => by
        let Spos' : Finset (BlockToken L_D1 × Fin h₁) := Spos.image (fun s => (s.2.1, s.2.2))
        let Sneg' : Finset (BlockToken L_D1 × Fin h₁) := Sneg.image (fun s => (s.2.1, s.2.2))
        have hnc' : ∀ a ∈ Spos', ∀ b ∈ Sneg', ¬ blockCopyConflict box a b := by
          intro a ha b hb
          obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp hb
          exact hnc s₁ hs1 s₂ hs2
        have hcrit := blockCopy_size_criterion hLD40 box Spos' Sneg' hnc'
        have hbi_eq : (Spos.biUnion (cfgOf π).selSupp) ∩ (Sneg.biUnion (cfgOf π).selSupp) =
            ((Spos'.biUnion (fun s => blockCells L_D1 s.1.1.1 s.1.2.1)) ∩
             (Sneg'.biUnion (fun s => blockCells L_D1 s.1.1.1 s.1.2.1))).map eD.symm.toEmbedding := by
          ext c
          simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_map, cfgOf, Spos', Sneg',
                     Finset.mem_image, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨s₁, hs1, c₁, hc1, rfl⟩, ⟨s₂, hs2, c₂, hc2, hce⟩⟩
            have hc12 : c₁ = c₂ := eD.symm.injective hce.symm
            subst hc12
            exact ⟨c₁, ⟨⟨(s₁.2.1, s₁.2.2), ⟨s₁, hs1, rfl⟩, hc1⟩, ⟨(s₂.2.1, s₂.2.2), ⟨s₂, hs2, rfl⟩, hc2⟩⟩, rfl⟩
          · rintro ⟨c₁, ⟨⟨a₁, ⟨s₁, hs1, rfl⟩, hc1⟩, ⟨a₂, ⟨s₂, hs2, rfl⟩, hc2⟩⟩, rfl⟩
            exact ⟨⟨s₁, hs1, c₁, hc1, rfl⟩, ⟨s₂, hs2, c₁, hc2, rfl⟩⟩
        rw [hbi_eq, Finset.card_map, hD_eq]; exact hcrit)
      hI'_max
    rw [Finset.card_map] at hge
    have hU0_12 : 12 ≤ U₀ := by
      have : 4 ≤ 2 ^ L₀ := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [U₀]; omega
    have hD1_16 : 16 ≤ D₁ := by rw [hD_eq]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hLD64)
    have hmin_ge : U₁ / 2048 ≤ min G₁ (U₀ / 6 * (D₁ - 3 * D₁ / 4)) := by
      apply le_min
      · dsimp [U₁]; omega
      · have h1 : D₁ / 4 ≤ D₁ - 3 * D₁ / 4 := by omega
        have h2 : U₁ = 64 * D₁ * U₀ := by dsimp [U₁]; rw [hT_eq]; ring
        have h3 : 4 * (D₁ / 4) = D₁ := by
          rw [hD_eq]
          have hpow : 2 ^ L_D1 = 4 * 2 ^ (L_D1 - 2) := by
            have h4 : (4 : ℕ) = 2 ^ 2 := by decide
            rw [h4, ← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow, Nat.mul_div_cancel_left _ (by omega)]
        have h4 : 6 * (U₀ / 6) = U₀ := by
          have : 2 ∣ 2 ^ L₀ := dvd_pow_self 2 (by omega)
          obtain ⟨k, hk⟩ := this
          dsimp [U₀]; rw [hk]
          have : 3 * (2 * k) = 6 * k := by ring
          rw [this, Nat.mul_div_cancel_left _ (by omega)]
        have h5 : 24 * (U₀ / 6 * (D₁ / 4)) = D₁ * U₀ := by
          calc 24 * (U₀ / 6 * (D₁ / 4)) = (4 * (D₁ / 4)) * (6 * (U₀ / 6)) := by ring
            _ = D₁ * U₀ := by rw [h3, h4]
        have h6 : U₁ / 2048 ≤ U₀ / 6 * (D₁ / 4) := by
          rw [h2]
          have : 64 * D₁ * U₀ = 1536 * (U₀ / 6 * (D₁ / 4)) := by
            calc 64 * D₁ * U₀ = 64 * (D₁ * U₀) := by ring
              _ = 64 * (24 * (U₀ / 6 * (D₁ / 4))) := by rw [← h5]
              _ = 1536 * (U₀ / 6 * (D₁ / 4)) := by ring
          omega
        exact le_trans h6 (Nat.mul_le_mul_left _ h1)
    exact le_trans hmin_ge hge
  -- Now prove existence of a good placement `π : Ω_all` by averaging the `Bern(p₁)` failure probability!
  set p₀ : ℝ := 1 / (2 ^ 60 : ℝ)
  set p₁ : ℝ := 1 / (2 ^ 120 : ℝ)
  have hp0_0 : 0 ≤ p₀ := by positivity
  have hp0_1 : p₀ ≤ 1 := by dsimp [p₀]; norm_num
  have hp1_0 : 0 ≤ p₁ := by positivity
  have hp1_1 : p₁ ≤ 1 := by dsimp [p₁]; norm_num
  have hmu0 : 16 ≤ p₀ * (U₀ : ℝ) := by
    have h1 : (2 ^ 64 : ℝ) ≤ (2 ^ L₀ : ℝ) := by exact_mod_cast (Nat.pow_le_pow_right (by omega) hL₀64 : 2 ^ 64 ≤ 2 ^ L₀)
    have hU0R : (U₀ : ℝ) = 3 * (2 ^ L₀ : ℝ) := by dsimp [U₀]; push_cast; ring
    rw [hU0R]; dsimp [p₀]; linarith
  -- Define the `CommonV` witness predicate and re-index `Fin U₁ ⊕ Fin U₁` to `CommonV`.
  let HasCommonWit (π : Ω_all) (S : Finset (CommonV T₁ U₀ Sel₁ G₁)) : Prop :=
    ∃ I : Finset (CommonV T₁ U₀ Sel₁ G₁),
      Maximal (fun t : Finset _ => (commonGraph (cfgOf π)).IsIndepSet (t : Set _)) I ∧
      (∀ v ∈ I, v ∉ S) ∧ (∃ x, Sum.inl x ∈ I) ∧ (∃ y, Sum.inr y ∈ I)
  have hfail_eq : ∀ π : Ω_all,
      (∑ ML : Finset (Fin U₁), ∑ MR : Finset (Fin U₁),
        bernoulliWeight p₁ ML * bernoulliWeight p₁ MR *
        (if HasBipWitness (HOf π) ML MR then (0 : ℝ) else 1)) =
      ∑ S : Finset (CommonV T₁ U₀ Sel₁ G₁), bernoulliWeight p₁ S *
        (if HasCommonWit π S then (0 : ℝ) else 1) := by
    intro π
    rw [bernoulli_pair_eq_sum_type]
    let eFin : Finset (CommonV T₁ U₀ Sel₁ G₁) ≃ Finset (Fin U₁ ⊕ Fin U₁) :=
      { toFun := fun S => S.map eV.toEmbedding
        invFun := fun S => S.map eV.symm.toEmbedding
        left_inv := fun S => by ext x; simp
        right_inv := fun S => by ext x; simp }
    symm
    refine Fintype.sum_equiv eFin _ _ fun S => ?_
    have hw : bernoulliWeight p₁ S = bernoulliWeight p₁ (eFin S) := by
      unfold bernoulliWeight
      simp only [eFin, Equiv.coe_fn_mk, Finset.card_map, Fintype.card_congr eV]
    rw [hw]; congr 1
    have hiff : HasCommonWit π S ↔
        HasBipWitness (HOf π) (Finset.univ.filter (fun a => Sum.inl a ∈ eFin S))
          (Finset.univ.filter (fun a => Sum.inr a ∈ eFin S)) := by
      constructor
      · rintro ⟨I, hImax, hIavoid, ⟨x, hx⟩, ⟨y, hy⟩⟩
        refine ⟨I.map eV.toEmbedding, ?_, ?_, ?_,
          ⟨eSide x, Finset.mem_map.mpr ⟨Sum.inl x, hx, rfl⟩⟩,
          ⟨eSide y, Finset.mem_map.mpr ⟨Sum.inr y, hy, rfl⟩⟩⟩
        · refine ⟨?_, ?_⟩
          · intro u hu v hv huv hadj
            obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
            exact hImax.1 hu' hv' (fun h => huv (by rw [h])) ((heV_adj π u' v').mp hadj)
          · intro t ht hsub u hu
            have hte : (commonGraph (cfgOf π)).IsIndepSet ((t.map eV.symm.toEmbedding : Finset _) : Set _) := by
              intro a ha b hb hab hadj
              obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
              obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
              exact ht ha' hb' (fun h => hab (by rw [h]))
                (by simpa [eV] using (heV_adj π (eV.symm a') (eV.symm b')).mpr hadj)
            have hsub' : I ⊆ t.map eV.symm.toEmbedding := fun a ha =>
              Finset.mem_map.mpr ⟨eV a, hsub (Finset.mem_map.mpr ⟨a, ha, rfl⟩), eV.symm_apply_apply a⟩
            exact Finset.mem_map.mpr ⟨eV.symm u, hImax.2 hte hsub' (Finset.mem_map.mpr ⟨u, hu, rfl⟩), eV.apply_symm_apply u⟩
        · intro a ha hmem
          obtain ⟨v, hvI, hv_eq⟩ := Finset.mem_map.mp hmem
          obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp ha).2
          exact hIavoid v hvI ((eV.injective (hv_eq.trans hw_eq.symm)) ▸ hwS)
        · intro a ha hmem
          obtain ⟨v, hvI, hv_eq⟩ := Finset.mem_map.mp hmem
          obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp ha).2
          exact hIavoid v hvI ((eV.injective (hv_eq.trans hw_eq.symm)) ▸ hwS)
      · rintro ⟨I, hImax, hML, hMR, ⟨x, hx⟩, ⟨y, hy⟩⟩
        refine ⟨I.map eV.symm.toEmbedding, ?_, ?_,
          ⟨eSide.symm x, Finset.mem_map.mpr ⟨Sum.inl x, hx, rfl⟩⟩,
          ⟨eSide.symm y, Finset.mem_map.mpr ⟨Sum.inr y, hy, rfl⟩⟩⟩
        · refine ⟨?_, ?_⟩
          · intro u hu v hv huv hadj
            obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
            exact hImax.1 hu' hv' (fun h => huv (by rw [h]))
              (by simpa [eV] using (heV_adj π (eV.symm u') (eV.symm v')).mpr hadj)
          · intro t ht hsub u hu
            have hte : (bipGraph (HOf π)).IsIndepSet ((t.map eV.toEmbedding : Finset _) : Set _) := by
              intro a ha b hb hab hadj
              obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
              obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
              exact ht ha' hb' (fun h => hab (by rw [h])) ((heV_adj π a' b').mp hadj)
            have hsub' : I ⊆ t.map eV.toEmbedding := fun a ha =>
              Finset.mem_map.mpr ⟨eV.symm a, hsub (Finset.mem_map.mpr ⟨a, ha, rfl⟩), eV.apply_symm_apply a⟩
            exact Finset.mem_map.mpr ⟨eV u, hImax.2 hte hsub' (Finset.mem_map.mpr ⟨u, hu, rfl⟩), eV.symm_apply_apply u⟩
        · intro v hvI hvS
          obtain ⟨u, huI, rfl⟩ := Finset.mem_map.mp hvI
          have huS : u ∈ eFin S := Finset.mem_map.mpr ⟨eV.symm u, hvS, eV.apply_symm_apply u⟩
          cases u with
          | inl a => exact hML a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, huS⟩) huI
          | inr a => exact hMR a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, huS⟩) huI
    exact if_congr hiff rfl rfl
  -- Define the two `S`-only bad events (`HeavyGrpEvt S` and `BadModeEvt S`):
  set k_cell := D₁ / 2 ^ 42
  have hkcell_eq : k_cell * 2 ^ 42 = D₁ := by
    have h1 : 2 ^ 42 ∣ D₁ := by rw [hD_eq]; exact Nat.pow_dvd_pow 2 (by omega)
    exact Nat.div_mul_cancel h1
  let leftMarks (S : Finset (CommonV T₁ U₀ Sel₁ G₁)) (g : Fin T₁) : Finset (Fin U₀) :=
    Finset.univ.filter (fun u : Fin U₀ => Sum.inl (Sum.inl (g, u)) ∈ S)
  let rightMarks (S : Finset (CommonV T₁ U₀ Sel₁ G₁)) (g : Fin T₁) : Finset (Fin U₀) :=
    Finset.univ.filter (fun u : Fin U₀ => Sum.inr (Sum.inl (g, u)) ∈ S)
  let HeavyGrpEvt (S : Finset (CommonV T₁ U₀ Sel₁ G₁)) : Prop :=
    k_cell < (Finset.univ.filter (fun g : Fin T₁ => p₀ * (U₀ : ℝ) / 2 < ((leftMarks S g).card : ℝ))).card +
             (Finset.univ.filter (fun g : Fin T₁ => p₀ * (U₀ : ℝ) / 2 < ((rightMarks S g).card : ℝ))).card
  let TokAvail (S : Finset (CommonV T₁ U₀ Sel₁ G₁)) (m : Fin M₁)
      (j : Fin (blockMaxLevel L_D1 + 1)) (k : Fin (blockQ L_D1 j.1)) (t : Fin (blockR j.1)) : Prop :=
    ∃ c : Fin h₁,
      Sum.inl (Sum.inr (Sum.inl (m, ⟨j, k, t⟩, c))) ∉ S ∧
      Sum.inr (Sum.inr (Sum.inl (m, ⟨j, k, t⟩, c))) ∉ S
  let BadModeEvt (S : Finset (CommonV T₁ U₀ Sel₁ G₁)) : Prop :=
    M₁ / 2 ≤ (Finset.univ.filter (fun m : Fin M₁ => ¬ blockSystemGood (L := L_D1) (TokAvail S m))).card
  -- Step 1: Bound `Pr_S(HeavyGrpEvt) ≤ exp(-U₁ / 2^109)` via `bernoulli_chernoff_upper` with `t = 8`.
  have hHeavy_prob : ∑ S : Finset (CommonV T₁ U₀ Sel₁ G₁),
      bernoulliWeight p₁ S * (if HeavyGrpEvt S then (1 : ℝ) else 0) ≤
      Real.exp (-(U₁ : ℝ) / (2 ^ 109 : ℝ)) := by
    let grpEmb : (Bool × Fin T₁ × Fin U₀) ↪ CommonV T₁ U₀ Sel₁ G₁ :=
      ⟨fun x => if x.1 then Sum.inr (Sum.inl (x.2.1, x.2.2)) else Sum.inl (Sum.inl (x.2.1, x.2.2)),
       fun ⟨b₁, g₁, u₁⟩ ⟨b₂, g₂, u₂⟩ h => by
         cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
         · rcases h with ⟨rfl, rfl⟩; rfl
         · rcases h with ⟨rfl, rfl⟩; rfl⟩
    set K_h : ℕ := T₁ * U₀ / 2 ^ 107
    -- If `HeavyGrpEvt S`, then at least `K_h` group vertices are in `S`.
    have himp : ∀ S, HeavyGrpEvt S →
        K_h ≤ (Finset.univ.filter (fun x : Bool × Fin T₁ × Fin U₀ => grpEmb x ∈ S)).card := by
      intro S hH
      let HL := Finset.univ.filter (fun g : Fin T₁ => p₀ * (U₀ : ℝ) / 2 < ((leftMarks S g).card : ℝ))
      let HR := Finset.univ.filter (fun g : Fin T₁ => p₀ * (U₀ : ℝ) / 2 < ((rightMarks S g).card : ℝ))
      have hcard_eq : (Finset.univ.filter (fun x : Bool × Fin T₁ × Fin U₀ => grpEmb x ∈ S)).card =
          (∑ g : Fin T₁, (leftMarks S g).card) + (∑ g : Fin T₁, (rightMarks S g).card) := by
        rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
        rw [add_comm]
        congr 1
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun g _ => ?_
          dsimp only [leftMarks]
          rw [Finset.card_filter]; rfl
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun g _ => ?_
          dsimp only [rightMarks]
          rw [Finset.card_filter]; rfl
      rw [hcard_eq]
      have hL_ge : (HL.card : ℝ) * (p₀ * (U₀ : ℝ) / 2) ≤ (∑ g : Fin T₁, ((leftMarks S g).card : ℝ)) := by
        calc (HL.card : ℝ) * (p₀ * (U₀ : ℝ) / 2)
            = ∑ _g ∈ HL, (p₀ * (U₀ : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ g ∈ HL, ((leftMarks S g).card : ℝ) := Finset.sum_le_sum fun g hg => le_of_lt (Finset.mem_filter.mp hg).2
          _ ≤ ∑ g : Fin T₁, ((leftMarks S g).card : ℝ) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      have hR_ge : (HR.card : ℝ) * (p₀ * (U₀ : ℝ) / 2) ≤ (∑ g : Fin T₁, ((rightMarks S g).card : ℝ)) := by
        calc (HR.card : ℝ) * (p₀ * (U₀ : ℝ) / 2)
            = ∑ _g ∈ HR, (p₀ * (U₀ : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ g ∈ HR, ((rightMarks S g).card : ℝ) := Finset.sum_le_sum fun g hg => le_of_lt (Finset.mem_filter.mp hg).2
          _ ≤ ∑ g : Fin T₁, ((rightMarks S g).card : ℝ) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      have hkcR : (k_cell : ℝ) ≤ (HL.card : ℝ) + (HR.card : ℝ) := by
        have : k_cell ≤ HL.card + HR.card := le_of_lt hH
        exact_mod_cast this
      have hsumR : (K_h : ℝ) ≤ ((∑ g : Fin T₁, (leftMarks S g).card) + (∑ g : Fin T₁, (rightMarks S g).card) : ℕ) := by
        push_cast
        have hK_le : (K_h : ℝ) ≤ (T₁ : ℝ) * (U₀ : ℝ) / (2 ^ 107 : ℝ) := by
          dsimp [K_h]; exact_mod_cast Nat.cast_div_le (m := T₁ * U₀) (n := 2 ^ 107)
        have hkc_eq : (k_cell : ℝ) * (p₀ * (U₀ : ℝ) / 2) = (T₁ : ℝ) * (U₀ : ℝ) / (2 ^ 107 : ℝ) := by
          have hkR : (k_cell : ℝ) * 2 ^ 42 = (D₁ : ℝ) := by exact_mod_cast hkcell_eq
          have hTR : (T₁ : ℝ) = 16 * (D₁ : ℝ) := by exact_mod_cast hT_eq
          dsimp [p₀]
          calc (k_cell : ℝ) * (1 / 2 ^ 60 * (U₀ : ℝ) / 2)
              = ((k_cell : ℝ) * 2 ^ 42) * (U₀ : ℝ) / 2 ^ 103 := by ring
            _ = (D₁ : ℝ) * (U₀ : ℝ) / 2 ^ 103 := by rw [hkR]
            _ = (16 * (D₁ : ℝ)) * (U₀ : ℝ) / 2 ^ 107 := by ring
            _ = (T₁ : ℝ) * (U₀ : ℝ) / (2 ^ 107 : ℝ) := by rw [hTR]
        have hpos : 0 ≤ p₀ * (U₀ : ℝ) / 2 := by positivity
        nlinarith
      exact_mod_cast hsumR
    -- Marginalize onto `Bool × Fin T₁ × Fin U₀` and apply `bernoulli_chernoff_upper` with `t = 8`!
    have hstep1 : ∑ S : Finset (CommonV T₁ U₀ Sel₁ G₁),
        bernoulliWeight p₁ S * (if HeavyGrpEvt S then (1 : ℝ) else 0) ≤
        ∑ S : Finset (CommonV T₁ U₀ Sel₁ G₁),
        bernoulliWeight p₁ S * (if K_h ≤ (Finset.univ.filter (fun x : Bool × Fin T₁ × Fin U₀ => grpEmb x ∈ S)).card
          then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun S _ => ?_
      have hw := bernoulliWeight_nonneg hp1_0 hp1_1 S
      by_cases hH : HeavyGrpEvt S
      · simp only [hH, himp S hH, ↓reduceIte]; exact le_rfl
      · simp only [hH, ↓reduceIte]; split_ifs <;> linarith
    have hmarg := bernoulli_marginal_prod_eq p₁ grpEmb (fun f =>
      if K_h ≤ (Finset.univ.filter (fun x : Bool × Fin T₁ × Fin U₀ => f x = true)).card then (1 : ℝ) else 0)
    have hEq_ind : ∀ S : Finset (CommonV T₁ U₀ Sel₁ G₁),
        (if K_h ≤ (Finset.univ.filter (fun x : Bool × Fin T₁ × Fin U₀ => grpEmb x ∈ S)).card
        then (1 : ℝ) else 0) =
        (if K_h ≤ (Finset.univ.filter (fun x : Bool × Fin T₁ × Fin U₀ => decide (grpEmb x ∈ S) = true)).card
        then (1 : ℝ) else 0) := fun S => by
      refine if_congr (Iff.of_eq (congrArg (K_h ≤ ·) (congrArg Finset.card ?_))) rfl rfl
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    simp_rw [hEq_ind] at hstep1
    rw [hmarg] at hstep1
    -- Convert `(α → Bool)` sum back to `Finset α` sum to call `bernoulli_chernoff_upper`!
    let eBool : Finset (Bool × Fin T₁ × Fin U₀) ≃ ((Bool × Fin T₁ × Fin U₀) → Bool) :=
      { toFun := fun S x => decide (x ∈ S)
        invFun := fun f => Finset.univ.filter (fun x => f x = true)
        left_inv := fun S => by ext x; simp
        right_inv := fun f => by funext x; cases h : f x <;> simp [h] }
    have htoFinset : ∑ f : (Bool × Fin T₁ × Fin U₀) → Bool,
        (∏ x, bernBool p₁ (f x)) *
        (if K_h ≤ (Finset.univ.filter (fun x => f x = true)).card then (1 : ℝ) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Bool × Fin T₁ × Fin U₀) => K_h ≤ S.card),
          bernoulliWeight p₁ S := by
      rw [Finset.sum_filter]
      symm
      refine Fintype.sum_equiv eBool _ _ fun S => ?_
      have hcard : (Finset.univ.filter (fun x => eBool S x = true)).card = S.card := by
        congr 1; ext x; simp [eBool]
      rw [hcard, bernoulliWeight_eq_prod_bernBool]
      split_ifs <;> simp [eBool]
    rw [htoFinset] at hstep1
    have hcher := bernoulli_chernoff_upper (α := Bool × Fin T₁ × Fin U₀) hp1_0 hp1_1 (t := 8) (by norm_num) K_h
    have hcard_prod : Fintype.card (Bool × Fin T₁ × Fin U₀) = 2 * T₁ * U₀ := by
      simp [Fintype.card_prod, Fintype.card_fin]; ring
    rw [hcard_prod] at hcher
    -- `(1 - p₁ + 8*p₁)^(2*T₁*U₀) / 8^K_h ≤ exp(14*T₁*U₀*p₁) / exp(2*K_h) ≤ exp(-U₁ / 2^109)`.
    have hnum : (1 - p₁ + p₁ * 8) ^ (2 * T₁ * U₀) ≤ Real.exp (14 * (T₁ : ℝ) * (U₀ : ℝ) * p₁) := by
      have hle : 1 - p₁ + p₁ * 8 ≤ Real.exp (7 * p₁) := by
        have := Real.add_one_le_exp (7 * p₁); linarith
      calc (1 - p₁ + p₁ * 8) ^ (2 * T₁ * U₀)
          ≤ (Real.exp (7 * p₁)) ^ (2 * T₁ * U₀) := pow_le_pow_left₀ (by dsimp [p₁]; norm_num) hle _
        _ = Real.exp (((2 * T₁ * U₀ : ℕ) : ℝ) * (7 * p₁)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (14 * (T₁ : ℝ) * (U₀ : ℝ) * p₁) := by congr 1; push_cast; ring
    have hden : Real.exp (2 * (K_h : ℝ)) ≤ (8 : ℝ) ^ K_h := by
      have he2 : Real.exp 2 ≤ 8 := by
        have h1 : Real.exp 1 ≤ 2.72 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; calc (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1 2
          _ ≤ 8 := by norm_num
      calc Real.exp (2 * (K_h : ℝ)) = (Real.exp 2) ^ K_h := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (8 : ℝ) ^ K_h := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 2)) he2 K_h
    have hKh_exact : (K_h : ℝ) = (T₁ : ℝ) * (U₀ : ℝ) / (2 ^ 107 : ℝ) := by
      have hdvd : 2 ^ 107 ∣ T₁ * U₀ := by
        have h1 : 2 ^ 107 ∣ T₁ := by
          rw [hT_eq, hD_eq]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) 16
        exact dvd_mul_of_dvd_left h1 U₀
      have hmul : K_h * 2 ^ 107 = T₁ * U₀ := Nat.div_mul_cancel hdvd
      have hmulR : (K_h : ℝ) * (2 ^ 107 : ℝ) = (T₁ : ℝ) * (U₀ : ℝ) := by exact_mod_cast hmul
      linarith [show (K_h : ℝ) = ((K_h : ℝ) * (2 ^ 107 : ℝ)) / (2 ^ 107 : ℝ) by ring]
    have hU1R : (U₁ : ℝ) = 4 * (T₁ : ℝ) * (U₀ : ℝ) := by dsimp [U₁]; push_cast; ring
    have hfinal : (1 - p₁ + p₁ * 8) ^ (2 * T₁ * U₀) / (8 : ℝ) ^ K_h ≤ Real.exp (-(U₁ : ℝ) / (2 ^ 109 : ℝ)) := by
      calc (1 - p₁ + p₁ * 8) ^ (2 * T₁ * U₀) / (8 : ℝ) ^ K_h
          ≤ Real.exp (14 * (T₁ : ℝ) * (U₀ : ℝ) * p₁) / Real.exp (2 * (K_h : ℝ)) :=
            div_le_div₀ (by positivity) hnum (Real.exp_pos _) hden
        _ = Real.exp (14 * (T₁ : ℝ) * (U₀ : ℝ) * p₁ - 2 * (K_h : ℝ)) := (Real.exp_sub _ _).symm
        _ ≤ Real.exp (-(U₁ : ℝ) / (2 ^ 109 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            rw [hKh_exact, hU1R]; dsimp [p₁]
            have hnn : (0 : ℝ) ≤ (T₁ : ℝ) * (U₀ : ℝ) := by positivity
            linarith
    exact le_trans hstep1 (le_trans hcher hfinal)
  -- Step 2: Bound `Pr_S(BadModeEvt) ≤ exp(-U₁ / (2^34 * L_D1^4))` via `lemma4_blockSystem_fail_prob_le`!
  have hBadMode_prob : ∑ S : Finset (CommonV T₁ U₀ Sel₁ G₁),
      bernoulliWeight p₁ S * (if BadModeEvt S then (1 : ℝ) else 0) ≤
      Real.exp (-(U₁ : ℝ) / (2 ^ 34 * (L_D1 : ℝ) ^ 4)) := by
    let selEmb : (Fin M₁ × BlockToken L_D1 × Fin h₁ × Fin 2) ↪ CommonV T₁ U₀ Sel₁ G₁ :=
      ⟨fun x => match x.2.2.2.val with
        | 0 => Sum.inl (Sum.inr (Sum.inl (x.1, x.2.1, x.2.2.1)))
        | _ => Sum.inr (Sum.inr (Sum.inl (x.1, x.2.1, x.2.2.1))),
       fun ⟨m₁, τ₁, c₁, ⟨k₁, hk1⟩⟩ ⟨m₂, τ₂, c₂, ⟨k₂, hk2⟩⟩ h => by
         interval_cases k₁ <;> interval_cases k₂ <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
         · rcases h with ⟨rfl, rfl, rfl⟩; rfl
         · rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩
    have hmarg := bernoulli_marginal_prod_eq p₁ selEmb (fun f =>
      if M₁ / 2 ≤ (Finset.univ.filter (fun m : Fin M₁ =>
        ¬ blockSystemGood (L := L_D1) (fun j k t =>
          ∃ c : Fin h₁, f (m, ⟨j, k, t⟩, c, ⟨0, by omega⟩) = false ∧
                        f (m, ⟨j, k, t⟩, c, ⟨1, by omega⟩) = false))).card then (1 : ℝ) else 0)
    have hEq_ind : ∀ S, (if BadModeEvt S then (1 : ℝ) else 0) =
        (if M₁ / 2 ≤ (Finset.univ.filter (fun m : Fin M₁ =>
          ¬ blockSystemGood (L := L_D1) (fun j k t =>
            ∃ c : Fin h₁, decide (selEmb (m, ⟨j, k, t⟩, c, ⟨0, by omega⟩) ∈ S) = false ∧
                          decide (selEmb (m, ⟨j, k, t⟩, c, ⟨1, by omega⟩) ∈ S) = false))).card
          then (1 : ℝ) else 0) := by
      intro S; congr 1
      dsimp only [BadModeEvt, TokAvail, selEmb]
      simp only [decide_eq_false_iff_not]; rfl
    simp_rw [hEq_ind, hmarg]
    -- Re-group `(Fin M₁ × BlockToken L_D1 × Fin h₁ × Fin 2 → Bool)` as `Fin M₁ → BlockToken L_D1 → (Fin h₁ × Fin 2 → Bool)`.
    let cur1 : (Fin M₁ × BlockToken L_D1 × Fin h₁ × Fin 2 → Bool) ≃
        (Fin M₁ → BlockToken L_D1 → (Fin h₁ × Fin 2 → Bool)) :=
      (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.curry _ _ _)
    have hcur : ∑ f : Fin M₁ × BlockToken L_D1 × Fin h₁ × Fin 2 → Bool,
        (∏ x, bernBool p₁ (f x)) *
        (if M₁ / 2 ≤ (Finset.univ.filter (fun m : Fin M₁ =>
          ¬ blockSystemGood (L := L_D1) (fun j k t =>
            ∃ c : Fin h₁, f (m, ⟨j, k, t⟩, c, ⟨0, by omega⟩) = false ∧
                          f (m, ⟨j, k, t⟩, c, ⟨1, by omega⟩) = false))).card then (1 : ℝ) else 0) =
        ∑ g ∈ Finset.univ.filter (fun g : Fin M₁ → BlockToken L_D1 → (Fin h₁ × Fin 2 → Bool) =>
          M₁ / 2 ≤ (Finset.univ.filter (fun m : Fin M₁ =>
            ¬ blockSystemGood (L := L_D1) (fun j k t =>
              ¬ ¬ (∃ c : Fin h₁, g m ⟨j, k, t⟩ (c, ⟨0, by omega⟩) = false ∧
                                  g m ⟨j, k, t⟩ (c, ⟨1, by omega⟩) = false)))).card),
          ∏ m : Fin M₁, ∏ τ : BlockToken L_D1, ∏ x : Fin h₁ × Fin 2, bernBool p₁ (g m τ x) := by
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv cur1 _ _ fun f => ?_
      have hp_eq : ∏ x : Fin M₁ × BlockToken L_D1 × Fin h₁ × Fin 2, bernBool p₁ (f x) =
          ∏ m : Fin M₁, ∏ τ : BlockToken L_D1, ∏ x : Fin h₁ × Fin 2, bernBool p₁ (f (m, τ, x)) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun m _ => Fintype.prod_prod_type _
      rw [hp_eq]; simp only [cur1, Equiv.trans_apply, Equiv.curry_apply, Equiv.piCongrRight_apply,
                             Pi.map_apply, Function.curry_apply, not_not]; split_ifs <;> ring
    rw [hcur]
    -- Apply `indep_prod_bad_count_le` across `Fin M₁`, where each mode `m` is bounded by `lemma4_blockSystem_fail_prob_le`!
    let wTok (v : Fin h₁ × Fin 2 → Bool) : ℝ := ∏ x : Fin h₁ × Fin 2, bernBool p₁ (v x)
    have hwTok_nn : ∀ v, 0 ≤ wTok v := fun v => Finset.prod_nonneg fun x _ => bernBool_nonneg hp1_0 hp1_1 (v x)
    have hwTok_sum : ∑ v : Fin h₁ × Fin 2 → Bool, wTok v = 1 := by
      dsimp [wTok]; rw [← Fintype.prod_sum]; simp [bernBool]
    let UnavTok (v : Fin h₁ × Fin 2 → Bool) : Prop :=
      ¬ (∃ c : Fin h₁, v (c, ⟨0, by omega⟩) = false ∧ v (c, ⟨1, by omega⟩) = false)
    have hunav_le : ∑ v ∈ Finset.univ.filter UnavTok, wTok v ≤ (2 * p₁) ^ h₁ := by
      -- `UnavTok v ↔ ∀ c : Fin h₁, ¬ (v (c, 0) = false ∧ v (c, 1) = false)`!
      let eC : (Fin h₁ × Fin 2 → Bool) ≃ (Fin h₁ → (Fin 2 → Bool)) := Equiv.curry _ _ _
      have heq : ∑ v ∈ Finset.univ.filter UnavTok, wTok v =
          ∑ g ∈ Finset.univ.filter (fun g : Fin h₁ → (Fin 2 → Bool) =>
            ∀ c ∈ (Finset.univ : Finset (Fin h₁)), ¬ (g c ⟨0, by omega⟩ = false ∧ g c ⟨1, by omega⟩ = false)),
            ∏ c : Fin h₁, ∏ k : Fin 2, bernBool p₁ (g c k) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Fintype.sum_equiv eC _ _ fun v => ?_
        have hiff : UnavTok v ↔ ∀ c ∈ (Finset.univ : Finset (Fin h₁)),
            ¬ (eC v c ⟨0, by omega⟩ = false ∧ eC v c ⟨1, by omega⟩ = false) := by
          simp [UnavTok, eC]
        have hp : wTok v = ∏ c : Fin h₁, ∏ k : Fin 2, bernBool p₁ (eC v c k) := by
          dsimp [wTok, eC]; exact Fintype.prod_prod_type _
        rw [hp]
        exact if_congr hiff rfl rfl
      rw [heq]
      have hprod := indep_prod_all_bad_eq (fun (_ : Fin h₁) (u : Fin 2 → Bool) => ∏ k : Fin 2, bernBool p₁ (u k))
        (fun _ => by rw [← Fintype.prod_sum]; simp [bernBool])
        (fun _ u => ¬ (u ⟨0, by omega⟩ = false ∧ u ⟨1, by omega⟩ = false)) Finset.univ
      have h1copy : ∑ u ∈ Finset.univ.filter (fun u : Fin 2 → Bool =>
          ¬ (u ⟨0, by omega⟩ = false ∧ u ⟨1, by omega⟩ = false)),
          ∏ k : Fin 2, bernBool p₁ (u k) ≤ 2 * p₁ := by
        have hcomp : ∑ u ∈ Finset.univ.filter (fun u : Fin 2 → Bool =>
            ¬ (u ⟨0, by omega⟩ = false ∧ u ⟨1, by omega⟩ = false)),
            ∏ k : Fin 2, bernBool p₁ (u k) = 1 - (1 - p₁) ^ 2 := by
          have h1 : Finset.univ.filter (fun u : Fin 2 → Bool =>
              ¬ (u ⟨0, by omega⟩ = false ∧ u ⟨1, by omega⟩ = false)) ∪ {fun _ : Fin 2 => false} = Finset.univ := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, iff_true]
            by_cases h : u ⟨0, by omega⟩ = false ∧ u ⟨1, by omega⟩ = false
            · right; funext ⟨k, hk⟩; interval_cases k; exact h.1; exact h.2
            · exact Or.inl h
          have hdisj : Disjoint (Finset.univ.filter (fun u : Fin 2 → Bool =>
              ¬ (u ⟨0, by omega⟩ = false ∧ u ⟨1, by omega⟩ = false))) {fun _ : Fin 2 => false} := by
            rw [Finset.disjoint_singleton_right]; simp
          have hsum1 : ∑ u : Fin 2 → Bool, ∏ k : Fin 2, bernBool p₁ (u k) = 1 := by
            rw [← Fintype.prod_sum]; simp [bernBool]
          rw [← h1, Finset.sum_union hdisj, Finset.sum_singleton] at hsum1
          have hfalse : ∏ _k : Fin 2, bernBool p₁ false = (1 - p₁) ^ 2 := by simp [bernBool]
          linarith
        rw [hcomp]
        have hsq : 1 - (1 - p₁) ^ 2 = 2 * p₁ - p₁ ^ 2 := by ring
        calc 1 - (1 - p₁) ^ 2 = 2 * p₁ - p₁ ^ 2 := by ring
          _ ≤ 2 * p₁ := sub_le_self _ (sq_nonneg p₁)
      calc ∑ g ∈ Finset.univ.filter (fun g : Fin h₁ → Fin 2 → Bool =>
              ∀ c ∈ (Finset.univ : Finset (Fin h₁)), ¬ (g c ⟨0, by omega⟩ = false ∧ g c ⟨1, by omega⟩ = false)),
              ∏ c : Fin h₁, ∏ k : Fin 2, bernBool p₁ (g c k)
          = ∏ _c : Fin h₁, ∑ u ∈ Finset.univ.filter (fun u : Fin 2 → Bool =>
              ¬ (u ⟨0, by omega⟩ = false ∧ u ⟨1, by omega⟩ = false)),
              ∏ k : Fin 2, bernBool p₁ (u k) := by convert hprod
        _ = (∑ u ∈ Finset.univ.filter (fun u : Fin 2 → Bool =>
              ¬ (u ⟨0, by omega⟩ = false ∧ u ⟨1, by omega⟩ = false)),
              ∏ k : Fin 2, bernBool p₁ (u k)) ^ h₁ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (2 * p₁) ^ h₁ := pow_le_pow_left₀ (Finset.sum_nonneg fun u _ =>
              Finset.prod_nonneg fun k _ => bernBool_nonneg hp1_0 hp1_1 (u k)) h1copy h₁
    have hmode_fail_le : ∀ _m : Fin M₁,
        ∑ g ∈ Finset.univ.filter (fun g : BlockToken L_D1 → (Fin h₁ × Fin 2 → Bool) =>
          ¬ blockSystemGood (L := L_D1) (fun j k t => ¬ UnavTok (g ⟨j, k, t⟩))),
          (∏ τ : BlockToken L_D1, wTok (g τ)) ≤
        Real.exp (-(h₁ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 24 * (L_D1 : ℝ) ^ 4)) := fun _ =>
      lemma4_blockSystem_fail_prob_le (L := L_D1) (h := h₁) hLD64 hh1_pos
        (fun _ => wTok) (fun _ => hwTok_nn) (fun _ => hwTok_sum) (fun _ => UnavTok)
        hp1_0 (by dsimp [p₁]; norm_num) (fun _ => hunav_le)
    let Wmode (g : BlockToken L_D1 → (Fin h₁ × Fin 2 → Bool)) : ℝ := ∏ τ : BlockToken L_D1, wTok (g τ)
    have hWmode_nn : ∀ g, 0 ≤ Wmode g := fun g => Finset.prod_nonneg fun τ _ => hwTok_nn (g τ)
    have hWmode_sum : ∑ g : BlockToken L_D1 → (Fin h₁ × Fin 2 → Bool), Wmode g = 1 := by
      dsimp [Wmode]; rw [← Fintype.prod_sum]; simp [hwTok_sum]
    have htail := indep_prod_bad_count_le (fun (_ : Fin M₁) => Wmode) (fun _ => hWmode_nn) (fun _ => hWmode_sum)
      (fun _ g => ¬ blockSystemGood (L := L_D1) (fun j k t => ¬ UnavTok (g ⟨j, k, t⟩)))
      (le_of_lt (Real.exp_pos _)) hmode_fail_le (M₁ / 2)
    rw [Fintype.card_fin] at htail
    -- Simplify `(choose M₁ (M₁/2)) * exp(-h₁ * D₁ / (2^24 * L_D1^4))^(M₁/2) ≤ exp(-U₁ / (2^34 * L_D1^4))`.
    have hch : (Nat.choose M₁ (M₁ / 2) : ℝ) ≤ (2 : ℝ) ^ M₁ := by exact_mod_cast Nat.choose_le_two_pow M₁ (M₁ / 2)
    have h2M : (2 : ℝ) ^ M₁ ≤ Real.exp (M₁ : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ M₁ ≤ (Real.exp 1) ^ M₁ := pow_le_pow_left₀ (by norm_num) h2e M₁
        _ = Real.exp (M₁ : ℝ) := by rw [← Real.exp_nat_mul]; simp
    have hM1_even : 2 * (M₁ / 2) = M₁ := by
      have h2 : 2 ∣ M₁ := dvd_pow_self 2 (by omega)
      obtain ⟨k, hk⟩ := h2; rw [hk, Nat.mul_div_cancel_left _ (by omega)]
    have hM1_halfR : ((M₁ / 2 : ℕ) : ℝ) = (M₁ : ℝ) / 2 := by
      have : 2 * ((M₁ / 2 : ℕ) : ℝ) = (M₁ : ℝ) := by exact_mod_cast hM1_even
      linarith
    have hU1_eq : (U₁ : ℝ) = 64 * (2 ^ L_D1 : ℝ) * (U₀ : ℝ) := by
      dsimp only [U₁]; rw [hT_eq, hD_eq]; push_cast; ring
    have hMhU0 : (U₀ : ℝ) ≤ 2 * ((M₁ : ℝ) * (h₁ : ℝ)) := by exact_mod_cast hh1_mul_ge
    have hexp_gap : (M₁ : ℝ) + (U₁ : ℝ) / (2 ^ 34 * (L_D1 : ℝ) ^ 4) ≤
        ((M₁ / 2 : ℕ) : ℝ) * ((h₁ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 24 * (L_D1 : ℝ) ^ 4)) := by
      rw [hM1_halfR, hU1_eq]
      have hLD4_pos : (0 : ℝ) < (L_D1 : ℝ) ^ 4 := by positivity
      -- Show `M₁ ≤ (U₀ * 2^L_D1) / (2^30 * L_D1^4)` (since `M₁ ≤ U₀ / 2` and `2^30 * L_D1^4 ≤ 2^L_D1`!).
      have hLD4_le : 2 ^ 30 * L_D1 ^ 4 ≤ 2 ^ L_D1 := by
        have hind : ∀ n : ℕ, 124 ≤ n → 2 ^ 30 * n ^ 4 ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have h4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
              have h1 : m ^ 3 ≤ m ^ 4 / 124 := by
                refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
                have : 124 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
                simpa [pow_succ', mul_comm] using this
              have h2 : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
              have h3 : m ^ 2 ≤ m ^ 3 := by
                have : 1 ≤ m := by omega
                calc m ^ 2 = m ^ 2 * 1 := by ring
                  _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ this
                  _ = m ^ 3 := by ring
              have h5 : m ≤ m ^ 3 := by
                have hm1 : 1 ≤ m := by omega
                have : m ≤ m ^ 2 := by
                  calc m = m * 1 := by ring
                    _ ≤ m * m := Nat.mul_le_mul_left _ hm1
                    _ = m ^ 2 := by ring
                exact le_trans this h3
              omega
            rw [pow_succ]
            calc 2 ^ 30 * (m + 1) ^ 4
                ≤ 2 ^ 30 * (2 * m ^ 4) := Nat.mul_le_mul_left _ h4
              _ = 2 ^ 30 * m ^ 4 * 2 := by ring
              _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_right 2 ih
        exact hind L_D1 hLD_ge
      have hLD4_leR : (2 ^ 30 : ℝ) * (L_D1 : ℝ) ^ 4 ≤ (2 ^ L_D1 : ℝ) := by exact_mod_cast hLD4_le
      have hM1_le_U0R : 2 * (M₁ : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hM1_le_U0
      have hM1_small : (M₁ : ℝ) ≤ (U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 31 * (L_D1 : ℝ) ^ 4) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (M₁ : ℝ) * (2 ^ 31 * (L_D1 : ℝ) ^ 4) = (2 * (M₁ : ℝ)) * (2 ^ 30 * (L_D1 : ℝ) ^ 4) := by ring
        rw [h1]; exact mul_le_mul hM1_le_U0R hLD4_leR (by positivity) (by positivity)
      have hmain : (U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 26 * (L_D1 : ℝ) ^ 4) ≤
          ((M₁ : ℝ) / 2) * ((h₁ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 24 * (L_D1 : ℝ) ^ 4)) := by
        have h1 : ((M₁ : ℝ) / 2) * ((h₁ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 24 * (L_D1 : ℝ) ^ 4)) =
            (2 * ((M₁ : ℝ) * (h₁ : ℝ))) * (2 ^ L_D1 : ℝ) / (2 ^ 26 * (L_D1 : ℝ) ^ 4) := by ring
        rw [h1]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMhU0 (by positivity)) (by positivity)
      have hterm2 : 64 * (2 ^ L_D1 : ℝ) * (U₀ : ℝ) / (2 ^ 34 * (L_D1 : ℝ) ^ 4) =
          (U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 28 * (L_D1 : ℝ) ^ 4) := by ring
      rw [hterm2]
      have hpos_q : 0 ≤ (U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (L_D1 : ℝ) ^ 4 := by positivity
      linarith [show (U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 31 * (L_D1 : ℝ) ^ 4) =
        ((U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (L_D1 : ℝ) ^ 4) / 2 ^ 31 by ring,
        show (U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 28 * (L_D1 : ℝ) ^ 4) =
        ((U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (L_D1 : ℝ) ^ 4) / 2 ^ 28 by ring,
        show (U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 26 * (L_D1 : ℝ) ^ 4) =
        ((U₀ : ℝ) * (2 ^ L_D1 : ℝ) / (L_D1 : ℝ) ^ 4) / 2 ^ 26 by ring]
    calc ∑ g ∈ Finset.univ.filter (fun g : Fin M₁ → BlockToken L_D1 → (Fin h₁ × Fin 2 → Bool) =>
            M₁ / 2 ≤ (Finset.univ.filter (fun m : Fin M₁ =>
              ¬ blockSystemGood (L := L_D1) (fun j k t => ¬ UnavTok (g m ⟨j, k, t⟩)))).card),
            ∏ m : Fin M₁, Wmode (g m)
        ≤ (Nat.choose M₁ (M₁ / 2) : ℝ) *
            (Real.exp (-(h₁ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 24 * (L_D1 : ℝ) ^ 4))) ^ (M₁ / 2) := htail
      _ ≤ Real.exp (M₁ : ℝ) *
            Real.exp (((M₁ / 2 : ℕ) : ℝ) * (-(h₁ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 24 * (L_D1 : ℝ) ^ 4))) := by
          rw [← Real.exp_nat_mul]
          exact mul_le_mul_of_nonneg_right (le_trans hch h2M) (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((M₁ : ℝ) - ((M₁ / 2 : ℕ) : ℝ) * ((h₁ : ℝ) * (2 ^ L_D1 : ℝ) / (2 ^ 24 * (L_D1 : ℝ) ^ 4))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(U₁ : ℝ) / (2 ^ 34 * (L_D1 : ℝ) ^ 4)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  -- Step 3: For any fixed good `S` (`¬ HeavyGrpEvt S ∧ ¬ BadModeEvt S`), placement failure prob `≤ exp(-U₁)`.
  have hPlace_prob : ∀ S : Finset (CommonV T₁ U₀ Sel₁ G₁),
      ¬ HeavyGrpEvt S → ¬ BadModeEvt S →
      (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) / (Fintype.card Ω_all : ℝ) ≤ Real.exp (-(U₁ : ℝ)) := by
    intro S hnotH hnotB
    let GoodModes : Finset (Fin M₁) :=
      Finset.univ.filter (fun m : Fin M₁ => blockSystemGood (L := L_D1) (TokAvail S m))
    have hGM_ge : M₁ / 2 ≤ GoodModes.card := by
      have hpart : (Finset.univ.filter (fun m : Fin M₁ => ¬ blockSystemGood (L := L_D1) (TokAvail S m))).card +
          GoodModes.card = M₁ := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        have hun : Finset.univ.filter (fun m : Fin M₁ => ¬ blockSystemGood (L := L_D1) (TokAvail S m)) ∪
            GoodModes = Finset.univ := by ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, GoodModes]; exact (iff_true _).mpr (Classical.em _).symm
        rw [hun, Finset.card_univ, Fintype.card_fin]
      dsimp [BadModeEvt] at hnotB; omega
    -- Show: if `¬ HasCommonWit π S`, then every `m ∈ GoodModes` has `≥ 2 * k_cell` failed cells!
    have hsub_modefail : ∀ π : Ω_all, ¬ HasCommonWit π S →
        ∀ m ∈ GoodModes, 2 * k_cell ≤ (Finset.univ.filter (fun c : Fin D₁ =>
          ¬ HasBipWitness H₀ ((leftMarks S (posGrp m c)).image (π m c).1)
                             ((rightMarks S (negGrp m c)).image (π m c).2))).card := by
      intro π hnoW m hm
      by_contra hlt; push Not at hlt
      apply hnoW
      have hm_good : blockSystemGood (L := L_D1) (TokAvail S m) := (Finset.mem_filter.mp hm).2
      let F0 : Finset (Fin (2 ^ L_D1)) :=
        (Finset.univ.filter (fun c : Fin D₁ =>
          ¬ HasBipWitness H₀ ((leftMarks S (posGrp m c)).image (π m c).1)
                             ((rightMarks S (negGrp m c)).image (π m c).2))).map eD.toEmbedding
      let F : Finset (Fin (2 ^ L_D1)) := if F0.Nonempty then F0 else {⟨0, by positivity⟩}
      have hF_ne : F.Nonempty := by dsimp [F]; split_ifs with h; exact h; exact Finset.singleton_nonempty _
      have hF_le : F.card ≤ blockM L_D1 0 / 64 := by
        have hm0 : 2 * k_cell ≤ blockM L_D1 0 / 64 := by
          have hbm0 : blockM L_D1 0 = 2 ^ (L_D1 - 30) := by
            unfold blockM blockA blockD
            have h30 : 64 * (0 + 1) ^ 2 * 2 ^ (24 + 0) = 2 ^ 30 := by norm_num
            rw [h30]
            have hpow : 2 ^ L_D1 = 2 ^ (L_D1 - 30) * 2 ^ 30 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow, Nat.mul_div_cancel _ (by positivity)]
          rw [hbm0]
          have hdiv64 : 2 ^ (L_D1 - 30) / 64 = 2 ^ (L_D1 - 36) := by
            have h64 : (64 : ℕ) = 2 ^ 6 := by decide
            rw [h64]
            have hpow : 2 ^ (L_D1 - 30) = 2 ^ (L_D1 - 36) * 2 ^ 6 := by rw [← pow_add]; congr 1; omega
            rw [hpow, Nat.mul_div_cancel _ (by positivity)]
          rw [hdiv64]
          have hk_eq : k_cell = 2 ^ (L_D1 - 42) := by
            have : k_cell * 2 ^ 42 = 2 ^ (L_D1 - 42) * 2 ^ 42 := by
              rw [hkcell_eq, hD_eq, ← pow_add, Nat.sub_add_cancel (by omega)]
            exact Nat.eq_of_mul_eq_mul_right (by positivity) this
          rw [hk_eq]
          have : 2 * 2 ^ (L_D1 - 42) = 2 ^ (L_D1 - 41) := by rw [← pow_succ']; congr 1; omega
          rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
        dsimp [F]; split_ifs with h
        · rw [Finset.card_map] at *; omega
        · rw [Finset.card_singleton]
          have : 1 ≤ k_cell := by
            have : 0 < D₁ / 2 ^ 42 := Nat.div_pos (by rw [hD_eq]; exact Nat.pow_le_pow_right (by omega) (by omega)) (by positivity)
            exact this
          omega
      obtain ⟨C₀, hC₀_ne, hC₀_avail, hC₀_nc, hF_cov⟩ :=
        blockSystem_cover hLD40 box hbox (TokAvail S m) hm_good F hF_ne hF_le
      -- For each `τ ∈ C₀`, choose an unmarked copy `pickC τ : Fin h₁`.
      let pickC (τ : BlockToken L_D1) : Fin h₁ :=
        if h : τ ∈ C₀ then Classical.choose (hC₀_avail τ h) else ⟨0, hh1_pos⟩
      let C : Finset Sel₁ := C₀.image (fun τ => (m, τ, pickC τ))
      -- For each uncovered cell `c : Fin D₁`, obtain a witness `W c` via `placedCellGraph_witness_of_hasBipWitness`.
      have hcell_wit : ∀ c : Fin D₁, c ∉ C.biUnion (cfgOf π).selSupp →
          HasBipWitness H₀ ((leftMarks S (posGrp m c)).image (π m c).1)
                           ((rightMarks S (negGrp m c)).image (π m c).2) := by
        intro c hc_uncov
        by_contra hfail
        have hcF0 : eD c ∈ F0 := Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hfail⟩, rfl⟩
        have hcF : eD c ∈ F := by
          dsimp [F]; simp only [show F0.Nonempty from ⟨eD c, hcF0⟩, ↓reduceIte]; exact hcF0
        obtain ⟨τ, hτC, hτcov⟩ := Finset.mem_biUnion.mp (hF_cov hcF)
        exact hc_uncov (Finset.mem_biUnion.mpr ⟨(m, τ, pickC τ), Finset.mem_image_of_mem _ hτC,
          Finset.mem_map.mpr ⟨eD c, hτcov, eD.symm_apply_apply c⟩⟩)
      let W (c : Fin D₁) : Finset (Fin U₀ ⊕ Fin U₀) :=
        if hc : c ∉ C.biUnion (cfgOf π).selSupp then
          Classical.choose (placedCellGraph_witness_of_hasBipWitness (cfgOf π) hinduced H₀ π rfl S m c (hcell_wit c hc))
        else ∅
      refine commonGraph_witness_of_cover (cfgOf π) m S C (hC₀_ne.image _)
        (fun s hs => by obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hs; rfl) ?_ ?_ W ?_ ?_ ?_ ?_
      · intro s₁ hs1 s₂ hs2 hconf
        obtain ⟨τ₁, hτ1, rfl⟩ := Finset.mem_image.mp hs1
        obtain ⟨τ₂, hτ2, rfl⟩ := Finset.mem_image.mp hs2
        rcases hconf with ⟨hne, ⟨heq, hbox_eq⟩ | hnd⟩
        · have hτne : τ₁ ≠ τ₂ := fun h => hne (by subst h; rfl)
          exact (hC₀_nc τ₁ hτ1 τ₂ hτ2 hτne).2 heq hbox_eq
        · have hτne : τ₁ ≠ τ₂ := fun h => hne (by subst h; rfl)
          exact hnd (hC₀_nc τ₁ hτ1 τ₂ hτ2 hτne).1
      · intro s hs
        obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hs
        dsimp only [pickC]; simp only [hτ, ↓reduceDIte]
        exact Classical.choose_spec (hC₀_avail τ hτ)
      · intro c hc; dsimp only [W]; simp only [hc]
        exact (Classical.choose_spec (placedCellGraph_witness_of_hasBipWitness (cfgOf π) hinduced H₀ π rfl S m c (hcell_wit c hc))).1
      · intro c hc; dsimp only [W]; simp only [hc]
        exact (Classical.choose_spec (placedCellGraph_witness_of_hasBipWitness (cfgOf π) hinduced H₀ π rfl S m c (hcell_wit c hc))).2.1
      · intro c hc; dsimp only [W]; simp only [hc]
        exact (Classical.choose_spec (placedCellGraph_witness_of_hasBipWitness (cfgOf π) hinduced H₀ π rfl S m c (hcell_wit c hc))).2.2
      · intro s hsm hs_notC
        by_cases hhit : ∃ s' ∈ C, ¬ Disjoint (blockCells L_D1 s.2.1.1.1 s.2.1.2.1) (blockCells L_D1 s'.2.1.1.1 s'.2.1.2.1)
        · obtain ⟨s', hs', hnd⟩ := hhit
          have hne : (s.2.1, s.2.2) ≠ (s'.2.1, s'.2.2) := by
            intro heq; apply hs_notC
            have hsm' : s'.1 = m := by obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hs'; rfl
            rcases s with ⟨ms, τs, cs⟩; rcases s' with ⟨ms', τs', cs'⟩
            dsimp at hsm hsm' heq; cases heq; subst hsm; subst hsm'; exact hs'
          exact Or.inl ⟨s', hs', ⟨hne, Or.inr hnd⟩, ⟨hne.symm, Or.inr fun hd => hnd hd.symm⟩⟩
        · push Not at hhit
          obtain ⟨c₀, hc₀⟩ := blockCells_nonempty hLD40 (Nat.lt_succ_iff.mp s.2.1.1.2) s.2.1.2.1
          refine Or.inr ⟨eD.symm c₀, Finset.mem_map.mpr ⟨c₀, hc₀, rfl⟩, fun hmem => ?_⟩
          obtain ⟨s', hs', hcs'⟩ := Finset.mem_biUnion.mp hmem
          obtain ⟨c₁, hc₁, hceq⟩ := Finset.mem_map.mp hcs'
          have hc01 : c₀ = c₁ := eD.symm.injective hceq.symm
          exact Finset.disjoint_left.mp (hhit s' hs') hc₀ (hc01 ▸ hc₁)
    -- Apply `section9_multi_mode_placement_fail_prob_le`!
    set E₀ : ℝ := (U₀ : ℝ) / (2 ^ 26 * (L₀ : ℝ) ^ 4)
    have hsec9 := section9_multi_mode_placement_fail_prob_le posGrp negGrp hpos_inj hneg_inj H₀
      hp0_0 hp0_1 hmu0 (le_of_lt (Real.exp_pos (-E₀)))
      (by simpa [E₀, U₀, neg_div] using hH₀_prob) (leftMarks S) (rightMarks S) k_cell
      (Nat.le_of_not_lt hnotH) GoodModes
    have hfilt_le : (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) ≤
        ((Finset.univ.filter (fun π : Ω_all => ∀ m ∈ GoodModes, 2 * k_cell ≤ (Finset.univ.filter (fun c : Fin D₁ =>
          ¬ HasBipWitness H₀ ((leftMarks S (posGrp m c)).image (π m c).1)
                             ((rightMarks S (negGrp m c)).image (π m c).2))).card)).card : ℝ) := by
      have h1 : (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) =
          ((Finset.univ.filter (fun π : Ω_all => ¬ HasCommonWit π S)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun π _ => by split_ifs <;> simp
      rw [h1]
      exact_mod_cast Finset.card_le_card fun π hπ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ π, hsub_modefail π (Finset.mem_filter.mp hπ).2⟩
    have hΩ_all_pos : (0 : ℝ) < (Fintype.card Ω_all : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω_all)
    have hle1 : (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) / (Fintype.card Ω_all : ℝ) ≤
        ((2 : ℝ) ^ D₁ * (2 * Real.exp (-E₀)) ^ k_cell) ^ GoodModes.card :=
      le_trans (div_le_div_of_nonneg_right hfilt_le (le_of_lt hΩ_all_pos)) hsec9
    -- Bound `(2^D₁ * (2 * exp(-E₀))^k_cell)^GoodModes.card ≤ exp(-U₁)`:
    have hE0_ge : 8 * (2 ^ 42 : ℝ) ≤ E₀ := by
      -- Need `2^71 * L₀^4 ≤ U₀ = 3 * 2^L₀` (true since `L₀ ≥ 2^23`).
      have hL0_big : 2 ^ 23 ≤ L₀ := by omega
      have hnat : 2 ^ 71 * L₀ ^ 4 ≤ 2 ^ L₀ := by
        have hind : ∀ n : ℕ, 2 ^ 23 ≤ n → 2 ^ 71 * n ^ 4 ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base =>
            have h1 : 2 ^ 71 * (2 ^ 23) ^ 4 = 2 ^ 163 := by rw [← pow_mul, ← pow_add]
            rw [h1]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
          | succ m hm ih =>
            have h4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
              have h1 : m ^ 3 ≤ m ^ 4 / 124 := by
                refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
                have : 124 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
                simpa [pow_succ', mul_comm] using this
              have h2 : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
              have h3 : m ^ 2 ≤ m ^ 3 := by
                calc m ^ 2 = m ^ 2 * 1 := by ring
                  _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ (by omega)
                  _ = m ^ 3 := by ring
              have h5 : m ≤ m ^ 3 := by
                have hm1 : 1 ≤ m := by omega
                have : m ≤ m ^ 2 := by
                  calc m = m * 1 := by ring
                    _ ≤ m * m := Nat.mul_le_mul_left _ hm1
                    _ = m ^ 2 := by ring
                exact le_trans this h3
              omega
            rw [pow_succ]
            calc 2 ^ 71 * (m + 1) ^ 4
                ≤ 2 ^ 71 * (2 * m ^ 4) := Nat.mul_le_mul_left _ h4
              _ = 2 ^ 71 * m ^ 4 * 2 := by ring
              _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_right 2 ih
        exact hind L₀ hL0_big
      have hnatR : (2 ^ 71 : ℝ) * (L₀ : ℝ) ^ 4 ≤ (2 ^ L₀ : ℝ) := by exact_mod_cast hnat
      have hU0R : (U₀ : ℝ) = 3 * (2 ^ L₀ : ℝ) := by dsimp [U₀]; push_cast; ring
      dsimp [E₀]; rw [le_div_iff₀ (by positivity), hU0R]; linarith
    have hbase : (2 : ℝ) ^ D₁ * (2 * Real.exp (-E₀)) ^ k_cell ≤ Real.exp (-(k_cell : ℝ) * E₀ / 2) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hkc_le : (k_cell : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast Nat.div_le_self D₁ (2 ^ 42)
      have hD1_eqR : (D₁ : ℝ) = (k_cell : ℝ) * 2 ^ 42 := by exact_mod_cast hkcell_eq.symm
      calc (2 : ℝ) ^ D₁ * (2 * Real.exp (-E₀)) ^ k_cell
          = (2 : ℝ) ^ (D₁ + k_cell) * (Real.exp (-E₀)) ^ k_cell := by rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ (Real.exp 1) ^ (D₁ + k_cell) * (Real.exp (-E₀)) ^ k_cell :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2e _) (by positivity)
        _ = Real.exp (((D₁ : ℝ) + (k_cell : ℝ)) - (k_cell : ℝ) * E₀) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (-(k_cell : ℝ) * E₀ / 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hkc_nn : (0 : ℝ) ≤ (k_cell : ℝ) := Nat.cast_nonneg _
            rw [hD1_eqR]
            have h1 : (k_cell : ℝ) * (2 ^ 42 + 1) ≤ (k_cell : ℝ) * (E₀ / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hkc_nn
            linarith
    have hbase_le1 : Real.exp (-(k_cell : ℝ) * E₀ / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ (k_cell : ℝ) * E₀ := by positivity
      linarith
    have hpow_le : ((2 : ℝ) ^ D₁ * (2 * Real.exp (-E₀)) ^ k_cell) ^ GoodModes.card ≤
        Real.exp (-((M₁ / 2 : ℕ) : ℝ) * ((k_cell : ℝ) * E₀ / 2)) := by
      calc ((2 : ℝ) ^ D₁ * (2 * Real.exp (-E₀)) ^ k_cell) ^ GoodModes.card
          ≤ (Real.exp (-(k_cell : ℝ) * E₀ / 2)) ^ GoodModes.card :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ ≤ (Real.exp (-(k_cell : ℝ) * E₀ / 2)) ^ (M₁ / 2) :=
            pow_le_pow_of_le_one (le_of_lt (Real.exp_pos _)) hbase_le1 hGM_ge
        _ = Real.exp (-((M₁ / 2 : ℕ) : ℝ) * ((k_cell : ℝ) * E₀ / 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_U1 : (U₁ : ℝ) ≤ ((M₁ / 2 : ℕ) : ℝ) * ((k_cell : ℝ) * E₀ / 2) := by
      have hM1_even : 2 * (M₁ / 2) = M₁ := by
        have h2 : 2 ∣ M₁ := dvd_pow_self 2 (by omega)
        obtain ⟨k, hk⟩ := h2; rw [hk, Nat.mul_div_cancel_left _ (by omega)]
      have hM1_halfR : ((M₁ / 2 : ℕ) : ℝ) = (M₁ : ℝ) / 2 := by
        have : 2 * ((M₁ / 2 : ℕ) : ℝ) = (M₁ : ℝ) := by exact_mod_cast hM1_even
        linarith
      have hU1R : (U₁ : ℝ) = 64 * (D₁ : ℝ) * (U₀ : ℝ) := by dsimp only [U₁]; rw [hT_eq]; push_cast; ring
      have hkcR : (k_cell : ℝ) * 2 ^ 42 = (D₁ : ℝ) := by exact_mod_cast hkcell_eq
      have hM_L : (2 ^ 76 : ℝ) * (L : ℝ) ^ 4 ≤ (M₁ : ℝ) := by
        have h1 : 2 ^ 76 * L ^ 4 ≤ L ^ 12 := by
          have hL8 : 2 ^ 76 ≤ L ^ 8 := by
            calc 2 ^ 76 ≤ (2 ^ 24) ^ 8 := by norm_num
              _ ≤ L ^ 8 := Nat.pow_le_pow_left hL 8
          calc 2 ^ 76 * L ^ 4 ≤ L ^ 8 * L ^ 4 := Nat.mul_le_mul_right _ hL8
            _ = L ^ 12 := by rw [← pow_add]
        exact_mod_cast le_trans h1 hM_ge
      have hL0L : (L₀ : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := by exact_mod_cast Nat.pow_le_pow_left hL₀_le 4
      rw [hM1_halfR, hU1R]; dsimp [E₀]
      have hpos_d : (0 : ℝ) < 2 ^ 26 * (L₀ : ℝ) ^ 4 := by positivity
      have h1 : ((M₁ : ℝ) / 2) * ((k_cell : ℝ) * ((U₀ : ℝ) / (2 ^ 26 * (L₀ : ℝ) ^ 4)) / 2) =
          (M₁ : ℝ) * ((k_cell : ℝ) * 2 ^ 42) * (U₀ : ℝ) / (2 ^ 70 * (L₀ : ℝ) ^ 4) := by ring
      rw [h1, hkcR, le_div_iff₀ (by positivity)]
      have hDU_nn : 0 ≤ (D₁ : ℝ) * (U₀ : ℝ) := by positivity
      have h2 : 64 * (2 ^ 70 * (L₀ : ℝ) ^ 4) ≤ (M₁ : ℝ) := by
        calc 64 * (2 ^ 70 * (L₀ : ℝ) ^ 4)
            = (2 ^ 76 : ℝ) * (L₀ : ℝ) ^ 4 := by ring
          _ ≤ (2 ^ 76 : ℝ) * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hL0L (by positivity)
          _ ≤ (M₁ : ℝ) := hM_L
      calc 64 * (D₁ : ℝ) * (U₀ : ℝ) * (2 ^ 70 * (L₀ : ℝ) ^ 4)
          = (64 * (2 ^ 70 * (L₀ : ℝ) ^ 4)) * ((D₁ : ℝ) * (U₀ : ℝ)) := by ring
        _ ≤ (M₁ : ℝ) * ((D₁ : ℝ) * (U₀ : ℝ)) := mul_le_mul_of_nonneg_right h2 hDU_nn
        _ = (M₁ : ℝ) * (D₁ : ℝ) * (U₀ : ℝ) := by ring
    exact le_trans hle1 (le_trans hpow_le (Real.exp_le_exp.mpr (by linarith)))
  -- Step 4: Fubini swap + combine the three exponential bounds → existence of fixed `π : Ω_all`!
  have havg_le : (∑ π : Ω_all, ∑ S : Finset (CommonV T₁ U₀ Sel₁ G₁),
        bernoulliWeight p₁ S * (if HasCommonWit π S then (0 : ℝ) else 1)) ≤
      (Fintype.card Ω_all : ℝ) * Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) := by
    have hΩ_all_pos : (0 : ℝ) < (Fintype.card Ω_all : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω_all)
    rw [← div_le_iff₀' hΩ_all_pos, Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ S : Finset (CommonV T₁ U₀ Sel₁ G₁),
        (∑ π : Ω_all, bernoulliWeight p₁ S * (if HasCommonWit π S then (0 : ℝ) else 1)) / (Fintype.card Ω_all : ℝ) ≤
        bernoulliWeight p₁ S * (if HeavyGrpEvt S then (1 : ℝ) else 0) +
        bernoulliWeight p₁ S * (if BadModeEvt S then (1 : ℝ) else 0) +
        bernoulliWeight p₁ S * Real.exp (-(U₁ : ℝ)) := by
      intro S
      rw [← Finset.mul_sum, mul_div_assoc]
      have hw := bernoulliWeight_nonneg hp1_0 hp1_1 S
      have hfrac_le : (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) / (Fintype.card Ω_all : ℝ) ≤ 1 := by
        rw [div_le_one hΩ_all_pos]
        calc (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1)
            ≤ ∑ _π : Ω_all, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (Fintype.card Ω_all : ℝ) := by simp
      have hmul_le : bernoulliWeight p₁ S * ((∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) / (Fintype.card Ω_all : ℝ)) ≤
          bernoulliWeight p₁ S := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac_le hw
      by_cases hH : HeavyGrpEvt S
      · simp only [hH, ↓reduceIte, mul_one]
        have hnn1 : 0 ≤ bernoulliWeight p₁ S * (if BadModeEvt S then (1 : ℝ) else 0) := by
          split_ifs <;> linarith
        have hnn2 : 0 ≤ bernoulliWeight p₁ S * Real.exp (-(U₁ : ℝ)) := mul_nonneg hw (le_of_lt (Real.exp_pos _))
        exact le_trans hmul_le (le_trans (le_add_of_nonneg_right hnn1) (le_add_of_nonneg_right hnn2))
      · by_cases hB : BadModeEvt S
        · simp only [hH, hB, ↓reduceIte, mul_zero, zero_add, mul_one]
          have hnn2 : 0 ≤ bernoulliWeight p₁ S * Real.exp (-(U₁ : ℝ)) := mul_nonneg hw (le_of_lt (Real.exp_pos _))
          exact le_trans hmul_le (le_add_of_nonneg_right hnn2)
        · simp only [hH, hB, ↓reduceIte, mul_zero, zero_add]
          exact mul_le_mul_of_nonneg_left (hPlace_prob S hH hB) hw
    have hsum3 : ∑ S : Finset (CommonV T₁ U₀ Sel₁ G₁),
        (∑ π : Ω_all, bernoulliWeight p₁ S * (if HasCommonWit π S then (0 : ℝ) else 1)) / (Fintype.card Ω_all : ℝ) ≤
        Real.exp (-(U₁ : ℝ) / (2 ^ 109 : ℝ)) +
        Real.exp (-(U₁ : ℝ) / (2 ^ 34 * (L_D1 : ℝ) ^ 4)) +
        Real.exp (-(U₁ : ℝ)) := by
      calc ∑ S, (∑ π : Ω_all, bernoulliWeight p₁ S * (if HasCommonWit π S then (0 : ℝ) else 1)) / (Fintype.card Ω_all : ℝ)
          ≤ ∑ S, (bernoulliWeight p₁ S * (if HeavyGrpEvt S then (1 : ℝ) else 0) +
                  bernoulliWeight p₁ S * (if BadModeEvt S then (1 : ℝ) else 0) +
                  bernoulliWeight p₁ S * Real.exp (-(U₁ : ℝ))) := Finset.sum_le_sum fun S _ => hterm S
        _ = (∑ S, bernoulliWeight p₁ S * (if HeavyGrpEvt S then (1 : ℝ) else 0)) +
            (∑ S, bernoulliWeight p₁ S * (if BadModeEvt S then (1 : ℝ) else 0)) +
            (∑ S, bernoulliWeight p₁ S) * Real.exp (-(U₁ : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ Real.exp (-(U₁ : ℝ) / (2 ^ 109 : ℝ)) +
            Real.exp (-(U₁ : ℝ) / (2 ^ 34 * (L_D1 : ℝ) ^ 4)) +
            Real.exp (-(U₁ : ℝ)) := by
            rw [bernoulli_sum_eq_one (α := CommonV T₁ U₀ Sel₁ G₁), one_mul]
            linarith [hHeavy_prob, hBadMode_prob]
    -- Absorb factor of 3: each of the 3 terms is `≤ (1/3) * exp(-U₁ / (2^110 * L_D1^4))`.
    have hLD1_ge1 : (1 : ℝ) ≤ (L_D1 : ℝ) ^ 4 := by
      have : 1 ≤ L_D1 ^ 4 := Nat.one_le_pow 4 L_D1 (by omega)
      exact_mod_cast this
    have hgap_ge2 : (2 : ℝ) ≤ (U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4) := by
      have hLD4_le : 2 ^ 30 * L_D1 ^ 4 ≤ 2 ^ L_D1 := by
        have hind : ∀ n : ℕ, 124 ≤ n → 2 ^ 30 * n ^ 4 ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have h4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
              have h1 : 124 * m ^ 3 ≤ m ^ 4 := by
                calc 124 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
                  _ = m ^ 4 := by ring
              have h2 : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
              have h3 : m ^ 2 ≤ m ^ 3 := by
                calc m ^ 2 = m ^ 2 * 1 := by ring
                  _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ (by omega)
                  _ = m ^ 3 := by ring
              have h5 : m ≤ m ^ 2 := by
                calc m = m * 1 := by ring
                  _ ≤ m * m := Nat.mul_le_mul_left _ (by omega)
                  _ = m ^ 2 := by ring
              omega
            calc 2 ^ 30 * (m + 1) ^ 4 ≤ 2 ^ 30 * (2 * m ^ 4) := Nat.mul_le_mul_left _ h4
              _ = 2 * (2 ^ 30 * m ^ 4) := by ring
              _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
        exact hind L_D1 hLD_ge
      have hU0_big : 2 ^ 81 ≤ U₀ := by
        have : 2 ^ 81 ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by omega) (by omega)
        dsimp [U₀]; omega
      have hU1_big : 2 * (2 ^ 110 * L_D1 ^ 4) ≤ U₁ := by
        have h1 : U₁ = 64 * 2 ^ L_D1 * U₀ := by
          dsimp [U₁]; rw [show T₁ = 16 * D₁ from hT_eq, show D₁ = 2 ^ L_D1 from hD_eq]; ring
        rw [h1]
        have h2 : 2 ^ 81 * (2 ^ 30 * L_D1 ^ 4) ≤ U₀ * 2 ^ L_D1 := Nat.mul_le_mul hU0_big hLD4_le
        have h3 : 2 * (2 ^ 110 * L_D1 ^ 4) = 2 ^ 81 * (2 ^ 30 * L_D1 ^ 4) := by ring
        calc 2 * (2 ^ 110 * L_D1 ^ 4) = 2 ^ 81 * (2 ^ 30 * L_D1 ^ 4) := h3
          _ ≤ U₀ * 2 ^ L_D1 := h2
          _ = 1 * (2 ^ L_D1 * U₀) := by ring
          _ ≤ 64 * (2 ^ L_D1 * U₀) := Nat.mul_le_mul_right _ (by omega)
          _ = 64 * 2 ^ L_D1 * U₀ := by ring
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hU1_big
    have h3_le : (3 : ℝ) ≤ Real.exp ((U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) := by
      linarith [Real.add_one_le_exp ((U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4))]
    have hle_each : ∀ x : ℝ, (U₁ : ℝ) / (2 ^ 109 * (L_D1 : ℝ) ^ 4) ≤ x →
        Real.exp (-x) ≤ (1 / 3 : ℝ) * Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) := by
      intro x hx
      have hmul : 3 * Real.exp (-x) ≤ Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) := by
        calc 3 * Real.exp (-x)
            ≤ Real.exp ((U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right h3_le (le_of_lt (Real.exp_pos _))
          _ = Real.exp ((U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4) - x) := by rw [← Real.exp_add, sub_eq_add_neg]
          _ ≤ Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) := by
              refine Real.exp_le_exp.mpr ?_
              rw [neg_div]
              have : (U₁ : ℝ) / (2 ^ 109 * (L_D1 : ℝ) ^ 4) = 2 * ((U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) := by ring
              linarith
      linarith
    have h1 : Real.exp (-(U₁ : ℝ) / (2 ^ 109 : ℝ)) ≤
        (1 / 3 : ℝ) * Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) := by
      rw [neg_div]; refine hle_each _ ?_
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc (2 ^ 109 : ℝ) = (2 ^ 109 : ℝ) * 1 := by ring
        _ ≤ (2 ^ 109 : ℝ) * (L_D1 : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hLD1_ge1 (by positivity)
    have h2 : Real.exp (-(U₁ : ℝ) / (2 ^ 34 * (L_D1 : ℝ) ^ 4)) ≤
        (1 / 3 : ℝ) * Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) := by
      rw [neg_div]; refine hle_each _ ?_
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h3 : Real.exp (-(U₁ : ℝ)) ≤
        (1 / 3 : ℝ) * Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)) := by
      refine hle_each _ ?_
      rw [div_le_iff₀ (by positivity)]
      have h109 : (1 : ℝ) ≤ 2 ^ 109 * (L_D1 : ℝ) ^ 4 := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (2 ^ 109 : ℝ) * (L_D1 : ℝ) ^ 4 := mul_le_mul (by norm_num) hLD1_ge1 (by norm_num) (by positivity)
      calc (U₁ : ℝ) = (U₁ : ℝ) * 1 := by ring
        _ ≤ (U₁ : ℝ) * (2 ^ 109 * (L_D1 : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h109 (by positivity)
    linarith
  obtain ⟨π₀, hπ₀⟩ := exists_of_sum_le havg_le
  refine ⟨HOf π₀, hdet_i π₀, ?_⟩
  rw [hfail_eq π₀]
  exact hπ₀


/-! ## Section 12: Stage 2 Parameters, Galois Two-Sided Mask Cover & Asymptotics -/

/-- Two-sided Galois mask cover existence (Section 13):
Given `BadL, BadR : (K × K × K) × Fin h → Prop` with `8 * (|BadL| + |BadR|) ≤ |(K × K × K) × Fin h|`,
there exists a compatible pair `(L, R)` and copy `c : Fin h` such that BOTH `(L, c)` avoids `BadL`
and `(R, c)` avoids `BadR`, `F_set ⊆ supp L.1 ∪ supp R.1`, and `|supp L.1 ∪ supp R.1| ≤ 3 * D / 4`. -/
theorem galois_mask_cover_exists_both (D h : ℕ) (hD : 1 ≤ D) (hh : 1 ≤ h) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Fintype K) (_ : DecidableEq K)
      (supp : K → Finset (Fin D)),
      Fintype.card K = 2 ^ D ∧
      ∀ (F_set : Finset (Fin D)), (F_set.card : ℝ) ≤ 2 * (1 / 2 ^ 42 : ℝ) * (D : ℝ) →
        ∀ (BadL BadR : (K × K × K) × Fin h → Prop) [DecidablePred BadL] [DecidablePred BadR],
          8 * ((Finset.univ.filter BadL).card + (Finset.univ.filter BadR).card) ≤
            Fintype.card ((K × K × K) × Fin h) →
          ∃ (L R : K × K × K) (c : Fin h),
            ¬ BadL (L, c) ∧ ¬ BadR (R, c) ∧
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
  intro F_set hF_le BadL BadR _ _ hBad_frac
  let F_vec : Fin D → ZMod 2 := fun i => if i ∈ F_set then 1 else 0
  let F_elem : K := e.symm F_vec
  have heF : e F_elem = F_vec := e.apply_symm_apply F_vec
  have hcov : ∀ u : K, F_set ⊆ supp u ∪ supp (u + F_elem) := by
    intro u i hi
    by_cases h0 : e u i = 0
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      rw [map_add, Pi.add_apply, h0, zero_add, heF]
      simp [F_vec, hi]
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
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
  let Ω := (K × K × K) × Fin h
  have : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
  have : Nonempty Ω := inferInstance
  let BadBoth (ω : Ω) : Prop := BadL ω ∨ BadR (maskCoverEquiv F_elem ω.1, ω.2)
  have hBadBoth_card : (Finset.univ.filter BadBoth).card ≤
      (Finset.univ.filter BadL).card + (Finset.univ.filter BadR).card := by
    have hsub : Finset.univ.filter BadBoth ⊆
        Finset.univ.filter BadL ∪ Finset.univ.filter (fun ω : Ω => BadR (maskCoverEquiv F_elem ω.1, ω.2)) := by
      intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with hL | hR
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hR⟩)
    have hRbij : (Finset.univ.filter (fun ω : Ω => BadR (maskCoverEquiv F_elem ω.1, ω.2))).card =
        (Finset.univ.filter BadR).card := by
      let eqR : Ω ≃ Ω := Equiv.prodCongr (maskCoverEquiv F_elem) (Equiv.refl (Fin h))
      refine Finset.card_bij (fun ω _ => eqR ω) ?_ ?_ ?_
      · intro ω hω; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
      · intro ω₁ _ ω₂ _ h; exact eqR.injective h
      · intro ω hω
        refine ⟨eqR.symm ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eqR.apply_symm_apply ω⟩
        have h1 : (maskCoverEquiv F_elem (eqR.symm ω).1, (eqR.symm ω).2) = ω := eqR.apply_symm_apply ω
        rw [h1]; exact (Finset.mem_filter.mp hω).2
    calc (Finset.univ.filter BadBoth).card
        ≤ (Finset.univ.filter BadL ∪ Finset.univ.filter (fun ω : Ω => BadR (maskCoverEquiv F_elem ω.1, ω.2))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter BadL).card + (Finset.univ.filter (fun ω : Ω => BadR (maskCoverEquiv F_elem ω.1, ω.2))).card :=
          Finset.card_union_le _ _
      _ = (Finset.univ.filter BadL).card + (Finset.univ.filter BadR).card := by rw [hRbij]
  have hBadBoth_frac : 8 * (Finset.univ.filter BadBoth).card ≤ Fintype.card Ω := by dsimp only [Ω]; omega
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
    section13_markov_unmarked_compatible_pair BadBoth size (by exact_mod_cast hD) (by norm_num) hBadBoth_frac havg
  have hnotL : ¬ BadL (L, c) := fun h => hnotBad (Or.inl h)
  have hnotR : ¬ BadR (maskCoverEquiv F_elem L, c) := fun h => hnotBad (Or.inr h)
  refine ⟨L, maskCoverEquiv F_elem L, c, hnotL, hnotR, maskCoverEquiv_compat F_elem L, hcov L.1, ?_⟩
  have hnat : 4 * (supp L.1 ∪ supp (L.1 + F_elem)).card ≤ 3 * D := by
    have : (4 : ℝ) * ((supp L.1 ∪ supp (L.1 + F_elem)).card : ℝ) ≤ (3 : ℝ) * (D : ℝ) := by
      dsimp only [size] at hsize; linarith
    exact_mod_cast this
  change (supp L.1 ∪ supp (L.1 + F_elem)).card ≤ 3 * D / 4
  omega

/-- Exact Stage 2 parameters determined from `L` (Sections 12–14). -/
def stage2B (L : ℕ) : ℕ := Nat.clog 2 (stage1LD L)
def stage2R (L : ℕ) : ℕ := 6 * stage2B L + 166
def stage2M (L : ℕ) : ℕ := 2 ^ stage2R L
def stage2P (L : ℕ) : ℕ := 4 * (stage2R L) ^ 2
def stage2K (L : ℕ) : ℕ := Nat.clog 2 ((stage2P L) ^ (16 * stage2R L))
def stage2T (L : ℕ) : ℕ := 2 ^ stage2K L
def stage2D (L : ℕ) : ℕ := stage2T L / 16
def stage2Q (L : ℕ) : ℕ := 2 ^ stage2D L

/-- Elementary `Nat` growth lemma: for `n ≥ 32`, `2^19 * n^2 ≤ 2^n`. -/
lemma pow2_ge_2pow19_sq {n : ℕ} (hn : 32 ≤ n) : 2 ^ 19 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by
      have : 2 * m + 1 ≤ m ^ 2 := by nlinarith
      have : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      omega
    calc 2 ^ 19 * (m + 1) ^ 2 ≤ 2 ^ 19 * (2 * m ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = 2 * (2 ^ 19 * m ^ 2) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

/-- Stage 2 parameter arithmetic for all `L` with `2^32 ≤ Nat.clog 2 L` (i.e. `L ≥ 2^(2^32)`). -/
lemma stage2_param_arith {L : ℕ} (hL : 2 ^ 32 ≤ Nat.clog 2 L) :
    2 ^ 24 ≤ L ∧
    Even (stage2R L) ∧
    166 ≤ stage2R L ∧
    124 ≤ stage2K L - 4 ∧
    stage2D L = 2 ^ (stage2K L - 4) ∧
    stage2T L = 16 * stage2D L ∧
    2 ^ 166 * (stage1LD L) ^ 6 ≤ stage2M L ∧
    stage1K L + stage2K L + 6 ≤ L / 2 ∧
    1 + stage2R L + 3 * stage2D L ≤ L / 2 := by
  have hL_gt1 : 1 < L := by
    by_contra h
    push Not at h
    have hz : Nat.clog 2 L = 0 := Nat.clog_of_right_le_one h 2
    omega
  have hL24 : 2 ^ 24 ≤ L := by
    have hlt := Nat.pow_pred_clog_lt_self 2 hL_gt1
    have h24 : 24 ≤ Nat.clog 2 L - 1 := by omega
    exact le_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) h24) hlt)
  have hL16 : 2 ^ 16 ≤ L := le_trans (by norm_num) hL24
  have ⟨_, _, hLD1_ge, _, _, hK1_le, _⟩ := stage1_param_arith hL16
  have hR_even : Even (stage2R L) := ⟨3 * stage2B L + 83, by unfold stage2R; ring⟩
  have hR_ge : 166 ≤ stage2R L := by unfold stage2R; omega
  have hK_ge : 128 ≤ stage2K L := by
    unfold stage2K stage2P
    have hP_ge : 2 ≤ 4 * (stage2R L) ^ 2 := by nlinarith
    have hpow : 2 ^ 128 ≤ (4 * (stage2R L) ^ 2) ^ (16 * stage2R L) := by
      calc 2 ^ 128 ≤ 2 ^ (16 * stage2R L) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (4 * (stage2R L) ^ 2) ^ (16 * stage2R L) := Nat.pow_le_pow_left hP_ge _
    have hc := Nat.clog_mono_right 2 hpow
    rwa [Nat.clog_pow 2 128 (by omega)] at hc
  have hD_eq : stage2D L = 2 ^ (stage2K L - 4) := by
    unfold stage2D stage2T
    have hsplit : 2 ^ stage2K L = 16 * 2 ^ (stage2K L - 4) := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by decide
      rw [h16, ← pow_add, show 4 + (stage2K L - 4) = stage2K L by omega]
    rw [hsplit, Nat.mul_div_right _ (by omega)]
  have hT_eq : stage2T L = 16 * stage2D L := by
    unfold stage2T; rw [hD_eq]
    have h16 : (16 : ℕ) = 2 ^ 4 := by decide
    rw [h16, ← pow_add, show 4 + (stage2K L - 4) = stage2K L by omega]
  have hM_ge : 2 ^ 166 * (stage1LD L) ^ 6 ≤ stage2M L := by
    unfold stage2M stage2R stage2B
    have h1 : stage1LD L ≤ 2 ^ Nat.clog 2 (stage1LD L) := Nat.le_pow_clog (by omega) _
    calc 2 ^ 166 * (stage1LD L) ^ 6
        ≤ 2 ^ 166 * (2 ^ Nat.clog 2 (stage1LD L)) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 6)
      _ = 2 ^ (6 * Nat.clog 2 (stage1LD L) + 166) := by rw [← pow_mul, ← pow_add]; ring_nf
  -- Asymptotic bounds using `c₁ = Nat.clog 2 L ≥ 2^32` and `c₂ = Nat.clog 2 c₁ ≥ 32`:
  set c₁ := Nat.clog 2 L
  set c₂ := Nat.clog 2 c₁
  have hc1_ge : 2 ^ 32 ≤ c₁ := hL
  have hc2_ge : 32 ≤ c₂ := by
    have := Nat.clog_mono_right 2 hc1_ge
    rwa [Nat.clog_pow 2 32 (by omega)] at this
  have hc1_gt : 2 ^ (c₂ - 1) < c₁ := Nat.pow_pred_clog_lt_self 2 (by
    have : 1 < 2 ^ 32 := by norm_num
    omega)
  have hL_gt : 2 ^ (c₁ - 1) < L := Nat.pow_pred_clog_lt_self 2 (by
    have : 1 < 2 ^ 24 := by norm_num
    omega)
  have hB_le : stage2B L ≤ 9 + 2 * c₂ := by
    unfold stage2B
    have hLD_le : stage1LD L ≤ 384 * c₁ ^ 2 := le_trans (Nat.sub_le _ _) hK1_le
    have hc1_le : c₁ ≤ 2 ^ c₂ := Nat.le_pow_clog (by omega) c₁
    have hpow : stage1LD L ≤ 2 ^ (9 + 2 * c₂) := by
      calc stage1LD L ≤ 384 * c₁ ^ 2 := hLD_le
        _ ≤ 2 ^ 9 * (2 ^ c₂) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hc1_le 2)
        _ = 2 ^ (9 + 2 * c₂) := by rw [← pow_mul, ← pow_add, mul_comm c₂ 2]
    have := Nat.clog_mono_right 2 hpow
    rwa [Nat.clog_pow 2 (9 + 2 * c₂) (by omega)] at this
  have hR_le : stage2R L ≤ 226 * c₂ := by unfold stage2R; omega
  have hK2_le : stage2K L ≤ 2 ^ 13 * c₂ ^ 2 := by
    unfold stage2K stage2P
    have hP_le : 4 * (stage2R L) ^ 2 ≤ 2 ^ (18 + c₂) := by
      have h1 : 4 * (stage2R L) ^ 2 ≤ 4 * (226 * c₂) ^ 2 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hR_le 2)
      have h2 : 4 * (226 * c₂) ^ 2 = 204304 * c₂ ^ 2 := by ring
      have h3 : 204304 * c₂ ^ 2 ≤ 2 ^ 18 * c₂ ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      have h4 : c₂ ^ 2 ≤ 2 ^ c₂ := by
        have := pow2_ge_2pow19_sq hc2_ge
        have hpos : 1 ≤ 2 ^ 19 := by norm_num
        calc c₂ ^ 2 = 1 * c₂ ^ 2 := by ring
          _ ≤ 2 ^ 19 * c₂ ^ 2 := Nat.mul_le_mul_right _ hpos
          _ ≤ 2 ^ c₂ := this
      calc 4 * (stage2R L) ^ 2 ≤ 2 ^ 18 * c₂ ^ 2 := by omega
        _ ≤ 2 ^ 18 * 2 ^ c₂ := Nat.mul_le_mul_left _ h4
        _ = 2 ^ (18 + c₂) := (pow_add 2 18 c₂).symm
    have hpow : (4 * (stage2R L) ^ 2) ^ (16 * stage2R L) ≤ 2 ^ ((18 + c₂) * (16 * stage2R L)) := by
      calc (4 * (stage2R L) ^ 2) ^ (16 * stage2R L)
          ≤ (2 ^ (18 + c₂)) ^ (16 * stage2R L) := Nat.pow_le_pow_left hP_le _
        _ = 2 ^ ((18 + c₂) * (16 * stage2R L)) := (pow_mul 2 _ _).symm
    have hc := Nat.clog_mono_right 2 hpow
    rw [Nat.clog_pow 2 _ (by omega)] at hc
    have hprod : (18 + c₂) * (16 * stage2R L) ≤ 2 ^ 13 * c₂ ^ 2 := by
      have h1 : 18 + c₂ ≤ 2 * c₂ := by omega
      have h2 : 16 * stage2R L ≤ 3616 * c₂ := by omega
      calc (18 + c₂) * (16 * stage2R L) ≤ (2 * c₂) * (3616 * c₂) := Nat.mul_le_mul h1 h2
        _ = 7232 * c₂ ^ 2 := by ring
        _ ≤ 2 ^ 13 * c₂ ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    exact le_trans hc hprod
  have hK2_le_c1 : stage2K L ≤ c₁ / 32 := by
    have h1 : 2 ^ 19 * c₂ ^ 2 ≤ 2 ^ c₂ := pow2_ge_2pow19_sq hc2_ge
    have h2 : 2 ^ c₂ = 2 * 2 ^ (c₂ - 1) := by
      nth_rw 1 [show c₂ = (c₂ - 1) + 1 by omega]; rw [pow_succ, mul_comm]
    have h3 : 2 ^ 18 * c₂ ^ 2 ≤ 2 ^ (c₂ - 1) := by omega
    have h4 : 32 * (2 ^ 13 * c₂ ^ 2) = 2 ^ 18 * c₂ ^ 2 := by ring
    omega
  have hT2_le_L : stage2T L ≤ L / 1024 := by
    unfold stage2T
    have hexp : stage2K L + 10 ≤ c₁ - 1 := by
      have : 2 ^ 32 ≤ c₁ := hc1_ge
      have h32 : 1024 ≤ c₁ := le_trans (by norm_num) hc1_ge
      omega
    have h1 : 2 ^ stage2K L * 1024 ≤ 2 ^ (c₁ - 1) := by
      have h10 : (1024 : ℕ) = 2 ^ 10 := by decide
      rw [h10, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) hexp
    omega
  -- Cleanly state both `≤ L / 512` bounds:
  have hK1_le_512 : stage1K L ≤ L / 512 := by
    have h1 : 2 ^ 19 * c₁ ^ 2 ≤ 2 ^ c₁ := pow2_ge_2pow19_sq (le_trans (by norm_num) hc1_ge)
    have h2 : 2 ^ c₁ = 2 * 2 ^ (c₁ - 1) := by
      have : 1 ≤ c₁ := le_trans (by norm_num) hc1_ge
      nth_rw 1 [show c₁ = (c₁ - 1) + 1 by omega]; rw [pow_succ, mul_comm]
    have h3 : 2 ^ 18 * c₁ ^ 2 ≤ 2 ^ (c₁ - 1) := by omega
    have h5 : 512 * stage1K L ≤ 2 ^ 18 * c₁ ^ 2 := by
      calc 512 * stage1K L ≤ 512 * (384 * c₁ ^ 2) := Nat.mul_le_mul_left 512 hK1_le
        _ = 196608 * c₁ ^ 2 := by ring
        _ ≤ 2 ^ 18 * c₁ ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hR2_le_L : stage2R L ≤ L / 1024 := by
    have hc2_le : 226 * c₂ ≤ 2 ^ 13 * c₂ ^ 2 := by nlinarith
    have h1a : stage2R L ≤ c₁ / 32 := by
      have h1b : 2 ^ 19 * c₂ ^ 2 ≤ 2 ^ c₂ := pow2_ge_2pow19_sq hc2_ge
      have h2b : 2 ^ c₂ = 2 * 2 ^ (c₂ - 1) := by
        nth_rw 1 [show c₂ = (c₂ - 1) + 1 by omega]; rw [pow_succ, mul_comm]
      have h3b : 32 * (2 ^ 13 * c₂ ^ 2) = 2 ^ 18 * c₂ ^ 2 := by ring
      omega
    have hc1_le_L : c₁ ≤ L / 1024 := by
      have h1b : 2 ^ 19 * c₁ ^ 2 ≤ 2 ^ c₁ := pow2_ge_2pow19_sq (le_trans (by norm_num) hc1_ge)
      have h2b : 2 ^ c₁ = 2 * 2 ^ (c₁ - 1) := by
        have : 1 ≤ c₁ := le_trans (by norm_num) hc1_ge
        nth_rw 1 [show c₁ = (c₁ - 1) + 1 by omega]; rw [pow_succ, mul_comm]
      have h3b : 1024 * c₁ ≤ 2 ^ 18 * c₁ ^ 2 := by
        have hsq : c₁ ≤ c₁ ^ 2 := by nlinarith
        calc 1024 * c₁ ≤ 1024 * c₁ ^ 2 := Nat.mul_le_mul_left 1024 hsq
          _ ≤ 2 ^ 18 * c₁ ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      omega
    omega
  have hK2_le_T2 : stage2K L ≤ stage2T L := Nat.le_of_lt Nat.lt_two_pow_self
  have hD2_le_T2 : stage2D L ≤ stage2T L := by omega
  refine ⟨hL24, hR_even, hR_ge, by omega, hD_eq, hT_eq, hM_ge, by omega, by omega⟩

/-! ## Section 13: Stage 1 → Stage 2 Fixed-Order Theorem (`stage2_fixed_order_exists_of_stage1`) -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- Abstract-parameter core of Stage 1 → Stage 2 (keeps `stage2T`/`stage2Q` opaque to `whnf`). -/
lemma stage2_fixed_order_core {U₁ L_D1 r₂ M₂ T₂ D₂ Q₂ kD2 : ℕ}
    (hR2_ge : 166 ≤ r₂) (hKD2_ge : 124 ≤ kD2)
    (hD2_eq : D₂ = 2 ^ kD2) (hT2_eq : T₂ = 16 * D₂)
    (hM2_eq : M₂ = 2 ^ r₂) (hQ2_eq : Q₂ = 2 ^ D₂)
    (hM2_ge : 2 ^ 166 * L_D1 ^ 6 ≤ M₂) (hLD1_ge : 124 ≤ L_D1)
    (hU1_ge_pow : 2 ^ 130 ≤ U₁)
    (hU1_big : 2 ^ 50 * (2 ^ 110 * L_D1 ^ 4) ≤ U₁)
    (h2MQ3_le_U1 : 2 * M₂ * Q₂ ^ 3 ≤ U₁)
    (posGrp negGrp : Fin M₂ → Fin D₂ → Fin T₂)
    (hpos_inj : ∀ m, Function.Injective (posGrp m))
    (hneg_inj : ∀ m, Function.Injective (negGrp m))
    (hinduced : ∀ m₁ m₂ c₁ c₂ c₃,
      posGrp m₁ c₁ = posGrp m₂ c₂ → negGrp m₁ c₃ = negGrp m₂ c₂ →
      m₁ = m₂ ∧ c₁ = c₂ ∧ c₃ = c₂)
    (H₁ : Fin U₁ → Fin U₁ → Prop)
    (hH₁_i : ∀ I : Finset (Fin U₁ ⊕ Fin U₁),
      Maximal (fun t : Finset _ => (bipGraph H₁).IsIndepSet (t : Set _)) I →
      U₁ / 2048 ≤ I.card)
    (hH₁_prob : ∑ ML : Finset (Fin U₁), ∑ MR : Finset (Fin U₁),
      bernoulliWeight (1 / (2 ^ 120 : ℝ)) ML * bernoulliWeight (1 / (2 ^ 120 : ℝ)) MR *
      (if HasBipWitness H₁ ML MR then (0 : ℝ) else 1) ≤
      Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4))) :
    let U₂ := 4 * T₂ * U₁
    ∃ H₂ : Fin U₂ → Fin U₂ → Prop,
      (∀ I : Finset (Fin U₂ ⊕ Fin U₂),
        Maximal (fun t : Finset _ => (bipGraph H₂).IsIndepSet (t : Set _)) I →
        U₂ / 2 ^ 20 ≤ I.card) ∧
      (∀ S : Finset (Fin U₂ ⊕ Fin U₂), S.card < U₂ / 2 ^ 200 →
        ∃ I : Finset (Fin U₂ ⊕ Fin U₂),
          Maximal (fun t : Finset _ => (bipGraph H₂).IsIndepSet (t : Set _)) I ∧
          (∀ v ∈ I, v ∉ S) ∧
          (∃ x : Fin U₂, Sum.inl x ∈ I) ∧ (∃ y : Fin U₂, Sum.inr y ∈ I)) := by
  classical
  dsimp only
  set U₂ := 4 * T₂ * U₁
  have hD2_pos : 1 ≤ D₂ := by rw [hD2_eq]; exact Nat.one_le_two_pow
  have hT2_pos : 1 ≤ T₂ := by omega
  have hM2_pos : 1 ≤ M₂ := by rw [hM2_eq]; exact Nat.one_le_two_pow
  have hQ2_pos : 1 ≤ Q₂ := by rw [hQ2_eq]; exact Nat.one_le_two_pow
  set denom := 2 * M₂ * Q₂ ^ 3
  have hdenom_pos : 1 ≤ denom := Nat.mul_pos (Nat.mul_pos (by decide) hM2_pos) (Nat.pow_pos hQ2_pos)
  have hdenom_le_TU : denom ≤ T₂ * U₁ := by
    calc denom ≤ U₁ := h2MQ3_le_U1
      _ = 1 * U₁ := by ring
      _ ≤ T₂ * U₁ := Nat.mul_le_mul_right U₁ hT2_pos
  set h₂ := (T₂ * U₁) / denom
  have hh2_pos : 1 ≤ h₂ := Nat.div_pos hdenom_le_TU hdenom_pos
  have hh2_mul_le : h₂ * denom ≤ T₂ * U₁ := Nat.div_mul_le_self (T₂ * U₁) denom
  have hh2_mul_ge : T₂ * U₁ ≤ 2 * (h₂ * denom) := by
    have hdiv := Nat.div_add_mod (T₂ * U₁) denom
    have hmod := Nat.mod_lt (T₂ * U₁) hdenom_pos
    have hle : denom ≤ h₂ * denom := by
      calc denom = 1 * denom := by ring
        _ ≤ h₂ * denom := Nat.mul_le_mul_right denom hh2_pos
    rw [mul_comm denom _] at hdiv; dsimp [h₂] at *; omega
  -- Obtain Galois two-sided mask cover.
  obtain ⟨K, _, _, _, _, supp, hcardK, hcover⟩ :=
    galois_mask_cover_exists_both D₂ h₂ hD2_pos hh2_pos
  -- Selector type `Sel₂ = Fin M₂ × (((K × K × K) × Fin h₂) ⊕ ((K × K × K) × Fin h₂))`.
  let HalfSel := (K × K × K) × Fin h₂
  let Sel₂ := Fin M₂ × (HalfSel ⊕ HalfSel)
  let toMaskSel : HalfSel ⊕ HalfSel → MaskSelector K
    | Sum.inl (L, c) => MaskSelector.left L c.1
    | Sum.inr (R, c) => MaskSelector.right R c.1
  have htoMaskSel_inj : Function.Injective toMaskSel := by
    intro x y h
    cases x with
    | inl a => cases y with
      | inl b => rcases a with ⟨La, ca⟩; rcases b with ⟨Lb, cb⟩; injection h with hL hc; exact congrArg Sum.inl (Prod.ext hL (Fin.ext hc))
      | inr b => cases h
    | inr a => cases y with
      | inl b => cases h
      | inr b => rcases a with ⟨Ra, ca⟩; rcases b with ⟨Rb, cb⟩; injection h with hR hc; exact congrArg Sum.inr (Prod.ext hR (Fin.ext hc))
  have hHalfSel_card : Fintype.card HalfSel = Q₂ ^ 3 * h₂ := by
    simp only [HalfSel, Fintype.card_prod, Fintype.card_fin, hcardK, hQ2_eq]
    ring
  have hSel2_card : Fintype.card Sel₂ = h₂ * denom := by
    simp only [Sel₂, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hHalfSel_card, denom]
    ring
  have hSel2_le : Fintype.card Sel₂ ≤ T₂ * U₁ := by rw [hSel2_card]; exact hh2_mul_le
  set G₂ := U₂ - T₂ * U₁ - Fintype.card Sel₂
  have h4TU2 : U₂ = 4 * (T₂ * U₁) := by dsimp [U₂]; ring
  have h2TU2 : 2 * T₂ * U₁ = 2 * (T₂ * U₁) := by ring
  have hG2_ge : 2 * T₂ * U₁ ≤ G₂ := by dsimp [G₂]; omega
  have hSide_card : Fintype.card (SideV T₂ U₁ Sel₂ G₂) = U₂ := by
    simp only [SideV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    dsimp [G₂]; omega
  let eSide : SideV T₂ U₁ Sel₂ G₂ ≃ Fin U₂ :=
    Fintype.equivOfCardEq (by rw [hSide_card, Fintype.card_fin])
  let eV : CommonV T₂ U₁ Sel₂ G₂ ≃ (Fin U₂ ⊕ Fin U₂) := eSide.sumCongr eSide
  -- Placement space `Ω_all = Fin M₂ → Fin D₂ → Perm (Fin U₁) × Perm (Fin U₁)`.
  let Ω_cell := Equiv.Perm (Fin U₁) × Equiv.Perm (Fin U₁)
  let Ω_all := Fin M₂ → Fin D₂ → Ω_cell
  let selConf (s₁ s₂ : Sel₂) : Prop :=
    ¬ ((toMaskSel s₁.2).mask supp).card ≤ 3 * D₂ / 4 ∨
    ¬ ((toMaskSel s₂.2).mask supp).card ≤ 3 * D₂ / 4 ∨
    ¬ maskSelectorCompat supp (3 * D₂ / 4) (toMaskSel s₁.2) (toMaskSel s₂.2)
  let cfgOf (π : Ω_all) : CommonGraphData T₂ U₁ M₂ D₂ Sel₂ G₂ :=
    { posGrp := posGrp
      negGrp := negGrp
      posGrp_inj := hpos_inj
      negGrp_inj := hneg_inj
      edgeAdj := placedEdgeAdj posGrp negGrp H₁ π
      induced_mode := fun m c₁ c₂ u₁ u₂ hne => placedEdgeAdj_induced posGrp negGrp hinduced H₁ π m c₁ c₂ u₁ u₂ hne
      selMode := fun s => s.1
      selSupp := fun s => (toMaskSel s.2).mask supp
      selConflict := selConf }
  let HOf (π : Ω_all) (x y : Fin U₂) : Prop := commonBipAdj (cfgOf π) (eSide.symm x) (eSide.symm y)
  have heV_adj : ∀ π u v, (bipGraph (HOf π)).Adj (eV u) (eV v) ↔ (commonGraph (cfgOf π)).Adj u v := by
    intro π u v; cases u <;> cases v <;> simp [bipGraph, commonGraph, HOf, eV, Equiv.symm_apply_apply]
  -- Part 1: Deterministic lower bound `i(HOf π) ≥ U₂ / 2^20` holds for EVERY placement `π`!
  have hdet_i : ∀ π : Ω_all, ∀ I : Finset (Fin U₂ ⊕ Fin U₂),
      Maximal (fun t : Finset _ => (bipGraph (HOf π)).IsIndepSet (t : Set _)) I →
      U₂ / 2 ^ 20 ≤ I.card := by
    intro π I hI
    let I' : Finset (CommonV T₂ U₁ Sel₂ G₂) := I.map eV.symm.toEmbedding
    have hI'_max : Maximal (fun t : Finset _ => (commonGraph (cfgOf π)).IsIndepSet (t : Set _)) I' := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv hadj
        obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
        exact hI.1 hu' hv' (fun h => huv (by rw [h]))
          (by simpa [eV] using (heV_adj π (eV.symm u') (eV.symm v')).mpr hadj)
      · intro t ht hsub x hx
        have hte : (bipGraph (HOf π)).IsIndepSet ((t.map eV.toEmbedding : Finset _) : Set _) := by
          intro u hu v hv huv hadj
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
          exact ht hu' hv' (fun h => huv (by rw [h])) ((heV_adj π u' v').mp hadj)
        have hIsub : I ⊆ t.map eV.toEmbedding := fun y hy =>
          Finset.mem_map.mpr ⟨eV.symm y, hsub (Finset.mem_map.mpr ⟨y, hy, rfl⟩), eV.apply_symm_apply y⟩
        exact Finset.mem_map.mpr ⟨eV x, hI.2 hte hIsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩), eV.symm_apply_apply x⟩
    have hcell_i : ∀ m (c : Fin D₂) (S : Finset (Fin U₁ ⊕ Fin U₁)),
        Maximal (fun t : Finset (Fin U₁ ⊕ Fin U₁) => (cellGraph (cfgOf π) m c).IsIndepSet (t : Set _)) S →
        U₁ / 2048 ≤ S.card := fun m c S hS =>
      placedCellGraph_maxIndep_card_ge (cfgOf π) hinduced H₁ hH₁_i π rfl m c S hS
    have hbound : ∀ m (Spos Sneg : Finset Sel₂), Spos.Nonempty → Sneg.Nonempty →
        (∀ s ∈ Spos, (cfgOf π).selMode s = m) → (∀ s ∈ Sneg, (cfgOf π).selMode s = m) →
        (∀ s₁ ∈ Spos, ∀ s₂ ∈ Sneg, ¬ (cfgOf π).selConflict s₁ s₂) →
        ((Spos.biUnion (cfgOf π).selSupp) ∩ (Sneg.biUnion (cfgOf π).selSupp)).card ≤ 3 * D₂ / 4 := by
      intro m Spos Sneg hpos_ne hneg_ne _ _ hnc
      let Sp' : Finset (MaskSelector K) := Spos.image (fun s => toMaskSel s.2)
      let Sn' : Finset (MaskSelector K) := Sneg.image (fun s => toMaskSel s.2)
      have hbiP : Spos.biUnion (cfgOf π).selSupp = Sp'.biUnion (MaskSelector.mask supp) := by
        ext c; simp [Sp', cfgOf]
      have hbiN : Sneg.biUnion (cfgOf π).selSupp = Sn'.biUnion (MaskSelector.mask supp) := by
        ext c; simp [Sn', cfgOf]
      rw [hbiP, hbiN]
      obtain ⟨sp0, hsp0⟩ := hpos_ne
      obtain ⟨sn0, hsn0⟩ := hneg_ne
      refine mask_size_criterion supp Sp' Sn' ⟨_, Finset.mem_image_of_mem _ hsp0⟩
        ⟨_, Finset.mem_image_of_mem _ hsn0⟩ ?_ ?_ ?_
      · intro s hs
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
        have h1 := hnc x hx sn0 hsn0
        dsimp only [cfgOf, selConf] at h1; push Not at h1; exact h1.1
      · intro s hs
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
        have h1 := hnc sp0 hsp0 y hy
        dsimp only [cfgOf, selConf] at h1; push Not at h1; exact h1.2.1
      · intro s₁ hs1 s₂ hs2
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs1
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs2
        have h1 := hnc x hx y hy
        dsimp only [cfgOf, selConf] at h1; push Not at h1; exact h1.2.2
    have hge := commonGraph_maxIndep_card_ge (cfgOf π) (Nat.div_le_self U₁ 2048) hcell_i hbound hI'_max
    rw [Finset.card_map] at hge
    have hmin_ge : U₂ / 2 ^ 20 ≤ min G₂ ((U₁ / 2048) * (D₂ - 3 * D₂ / 4)) := by
      have hD4 : D₂ / 4 ≤ D₂ - 3 * D₂ / 4 := by omega
      have hD2_div : D₂ = 4 * (D₂ / 4) := by
        have h4 : 2 ^ 2 ∣ D₂ := hD2_eq ▸ Nat.pow_dvd_pow 2 (by omega)
        omega
      have hU1_ge : 2048 ≤ U₁ := le_trans (by norm_num : 2048 ≤ 2 ^ 130) hU1_ge_pow
      have hU1_div : U₁ ≤ 2 * (2048 * (U₁ / 2048)) := by omega
      have hU2_eq : U₂ = 64 * D₂ * U₁ := by
        dsimp [U₂]; rw [show T₂ = 16 * D₂ from hT2_eq]; ring
      have hpart2 : U₂ ≤ 2 ^ 20 * ((U₁ / 2048) * (D₂ - 3 * D₂ / 4)) := by
        have hmul1 : U₁ * D₂ ≤ 2 * (2048 * (U₁ / 2048)) * (4 * (D₂ / 4)) :=
          Nat.mul_le_mul hU1_div (by omega)
        have hmul2 : (U₁ / 2048) * (D₂ / 4) ≤ (U₁ / 2048) * (D₂ - 3 * D₂ / 4) :=
          Nat.mul_le_mul_left _ hD4
        have h64 : U₂ = 64 * (U₁ * D₂) := by rw [hU2_eq]; ring
        have hconst : 64 * (2 * (2048 * (U₁ / 2048)) * (4 * (D₂ / 4))) =
            2 ^ 20 * ((U₁ / 2048) * (D₂ / 4)) := by ring
        calc U₂ = 64 * (U₁ * D₂) := h64
          _ ≤ 64 * (2 * (2048 * (U₁ / 2048)) * (4 * (D₂ / 4))) := Nat.mul_le_mul_left 64 hmul1
          _ = 2 ^ 20 * ((U₁ / 2048) * (D₂ / 4)) := hconst
          _ ≤ 2 ^ 20 * ((U₁ / 2048) * (D₂ - 3 * D₂ / 4)) := Nat.mul_le_mul_left _ hmul2
      refine le_min ?_ ?_
      · have : U₂ / 2 ^ 20 ≤ 2 * T₂ * U₁ := by omega
        exact le_trans this hG2_ge
      · exact Nat.div_le_of_le_mul (by linarith)
    exact le_trans hmin_ge hge
  -- Part 2: Union bound over all `S : Finset (CommonV T₂ U₁ Sel₂ G₂)` with `S.card < U₂ / 2^200`!
  set p₁ : ℝ := 1 / (2 ^ 120 : ℝ)
  have hp1_0 : 0 ≤ p₁ := by positivity
  have hp1_1 : p₁ ≤ 1 := by dsimp [p₁]; norm_num
  have hmu1 : 16 ≤ p₁ * (U₁ : ℝ) := by
    have h1 : 2 ^ 124 ≤ U₁ := le_trans (Nat.pow_le_pow_right (by omega) (by decide : 124 ≤ 130)) hU1_ge_pow
    have h1R : (2 ^ 124 : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast h1
    dsimp [p₁]; linarith
  set k_cell := D₂ / 2 ^ 42
  have hkcell_eq : k_cell * 2 ^ 42 = D₂ := by
    have h1 : 2 ^ 42 ∣ D₂ := hD2_eq ▸ Nat.pow_dvd_pow 2 (by omega)
    exact Nat.div_mul_cancel h1
  let HasCommonWit (π : Ω_all) (S : Finset (CommonV T₂ U₁ Sel₂ G₂)) : Prop :=
    ∃ I : Finset (CommonV T₂ U₁ Sel₂ G₂),
      Maximal (fun t : Finset _ => (commonGraph (cfgOf π)).IsIndepSet (t : Set _)) I ∧
      (∀ v ∈ I, v ∉ S) ∧ (∃ x, Sum.inl x ∈ I) ∧ (∃ y, Sum.inr y ∈ I)
  -- For any fixed `S` with `S.card < U₂ / 2^200`, the fraction of placements failing `HasCommonWit π S` is `≤ exp(-4 * U₂)`.
  have hS_fail : ∀ S : Finset (CommonV T₂ U₁ Sel₂ G₂), S.card < U₂ / 2 ^ 200 →
      (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) / (Fintype.card Ω_all : ℝ) ≤
        Real.exp (-4 * (U₂ : ℝ)) := by
    intro S hS_card
    let ML (g : Fin T₂) : Finset (Fin U₁) := Finset.univ.filter (fun u => Sum.inl (Sum.inl (g, u)) ∈ S)
    let MR (g : Fin T₂) : Finset (Fin U₁) := Finset.univ.filter (fun u => Sum.inr (Sum.inl (g, u)) ∈ S)
    -- 1. Heavy groups bound: `HeavyL.card + HeavyR.card ≤ k_cell`.
    have hheavy : (Finset.univ.filter (fun g : Fin T₂ => p₁ * (U₁ : ℝ) / 2 < ((ML g).card : ℝ))).card +
        (Finset.univ.filter (fun g : Fin T₂ => p₁ * (U₁ : ℝ) / 2 < ((MR g).card : ℝ))).card ≤ k_cell := by
      let HL := Finset.univ.filter (fun g : Fin T₂ => p₁ * (U₁ : ℝ) / 2 < ((ML g).card : ℝ))
      let HR := Finset.univ.filter (fun g : Fin T₂ => p₁ * (U₁ : ℝ) / 2 < ((MR g).card : ℝ))
      have hdisjL : Set.PairwiseDisjoint (HL : Set (Fin T₂)) (fun g => (ML g).image (fun u => (Sum.inl (Sum.inl (g, u)) : CommonV T₂ U₁ Sel₂ G₂))) := by
        intro g₁ _ g₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hv2
        exact hne (congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj heq))).symm
      have hdisjR : Set.PairwiseDisjoint (HR : Set (Fin T₂)) (fun g => (MR g).image (fun u => (Sum.inr (Sum.inl (g, u)) : CommonV T₂ U₁ Sel₂ G₂))) := by
        intro g₁ _ g₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hv2
        exact hne (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj heq))).symm
      have hsubL : HL.biUnion (fun g => (ML g).image (fun u => (Sum.inl (Sum.inl (g, u)) : CommonV T₂ U₁ Sel₂ G₂))) ⊆ S := by
        intro v hv; obtain ⟨g, _, hvg⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvg; exact (Finset.mem_filter.mp hu).2
      have hsubR : HR.biUnion (fun g => (MR g).image (fun u => (Sum.inr (Sum.inl (g, u)) : CommonV T₂ U₁ Sel₂ G₂))) ⊆ S := by
        intro v hv; obtain ⟨g, _, hvg⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvg; exact (Finset.mem_filter.mp hu).2
      have hdisjLR : Disjoint
          (HL.biUnion (fun g => (ML g).image (fun u => (Sum.inl (Sum.inl (g, u)) : CommonV T₂ U₁ Sel₂ G₂))))
          (HR.biUnion (fun g => (MR g).image (fun u => (Sum.inr (Sum.inl (g, u)) : CommonV T₂ U₁ Sel₂ G₂)))) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        obtain ⟨g₁, _, h1⟩ := Finset.mem_biUnion.mp hv1; obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨g₂, _, h2⟩ := Finset.mem_biUnion.mp hv2; obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp h2
        exact Sum.inr_ne_inl heq
      have hsum_le_S : ((∑ g ∈ HL, (ML g).card) + (∑ g ∈ HR, (MR g).card) : ℕ) ≤ S.card := by
        have h1 : (HL.biUnion (fun g => (ML g).image (fun u => (Sum.inl (Sum.inl (g, u)) : CommonV T₂ U₁ Sel₂ G₂)))).card =
            ∑ g ∈ HL, (ML g).card := by
          rw [Finset.card_biUnion hdisjL]
          refine Finset.sum_congr rfl fun g _ => Finset.card_image_of_injective _ (fun _ _ h =>
            congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h)))
        have h2 : (HR.biUnion (fun g => (MR g).image (fun u => (Sum.inr (Sum.inl (g, u)) : CommonV T₂ U₁ Sel₂ G₂)))).card =
            ∑ g ∈ HR, (MR g).card := by
          rw [Finset.card_biUnion hdisjR]
          refine Finset.sum_congr rfl fun g _ => Finset.card_image_of_injective _ (fun _ _ h =>
            congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h)))
        rw [← h1, ← h2, ← Finset.card_union_of_disjoint hdisjLR]
        exact Finset.card_le_card (Finset.union_subset hsubL hsubR)
      have hlowR : ((HL.card + HR.card : ℕ) : ℝ) * (p₁ * (U₁ : ℝ) / 2) ≤ (S.card : ℝ) := by
        have hL : (HL.card : ℝ) * (p₁ * (U₁ : ℝ) / 2) ≤ ∑ g ∈ HL, ((ML g).card : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun g hg => le_of_lt (Finset.mem_filter.mp hg).2
        have hR : (HR.card : ℝ) * (p₁ * (U₁ : ℝ) / 2) ≤ ∑ g ∈ HR, ((MR g).card : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun g hg => le_of_lt (Finset.mem_filter.mp hg).2
        have hS_R : ((∑ g ∈ HL, (ML g).card : ℕ) : ℝ) + ((∑ g ∈ HR, (MR g).card : ℕ) : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast hsum_le_S
        push_cast at hS_R ⊢; linarith
      have hS_leR : (S.card : ℝ) ≤ (U₂ : ℝ) / (2 ^ 200 : ℝ) := by
        have : S.card * 2 ^ 200 ≤ U₂ := by omega
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast this
      have hU2_R : (U₂ : ℝ) = 64 * (D₂ : ℝ) * (U₁ : ℝ) := by
        have : U₂ = 64 * D₂ * U₁ := by dsimp [U₂]; rw [show T₂ = 16 * D₂ from hT2_eq]; ring
        exact_mod_cast this
      have hU1_posR : (0 : ℝ) < (U₁ : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 2 ^ 130) hU1_ge_pow
      have hkcR : (k_cell : ℝ) * (2 ^ 42 : ℝ) = (D₂ : ℝ) := by exact_mod_cast hkcell_eq
      have hboundR : ((HL.card + HR.card : ℕ) : ℝ) ≤ (k_cell : ℝ) := by
        have h1 : ((HL.card + HR.card : ℕ) : ℝ) * ((U₁ : ℝ) / (2 ^ 121 : ℝ)) ≤
            (64 * ((k_cell : ℝ) * (2 ^ 42 : ℝ)) * (U₁ : ℝ)) / (2 ^ 200 : ℝ) := by
          have hp1eq : p₁ * (U₁ : ℝ) / 2 = (U₁ : ℝ) / (2 ^ 121 : ℝ) := by dsimp [p₁]; ring
          rw [← hp1eq, hkcR, ← hU2_R]; exact le_trans hlowR hS_leR
        have h2 : (64 * ((k_cell : ℝ) * (2 ^ 42 : ℝ)) * (U₁ : ℝ)) / (2 ^ 200 : ℝ) ≤
            (k_cell : ℝ) * ((U₁ : ℝ) / (2 ^ 121 : ℝ)) := by
          have hnn : (0 : ℝ) ≤ (k_cell : ℝ) * (U₁ : ℝ) := by positivity
          have : (64 * ((k_cell : ℝ) * (2 ^ 42 : ℝ)) * (U₁ : ℝ)) / (2 ^ 200 : ℝ) =
              ((64 * 2 ^ 42 : ℝ) / 2 ^ 200) * ((k_cell : ℝ) * (U₁ : ℝ)) := by ring
          have h3 : (k_cell : ℝ) * ((U₁ : ℝ) / (2 ^ 121 : ℝ)) =
              ((1 : ℝ) / 2 ^ 121) * ((k_cell : ℝ) * (U₁ : ℝ)) := by ring
          rw [this, h3]
          exact mul_le_mul_of_nonneg_right (by norm_num) hnn
        have hpos : (0 : ℝ) < (U₁ : ℝ) / (2 ^ 121 : ℝ) := by positivity
        exact le_of_mul_le_mul_right (le_trans h1 h2) hpos
      exact_mod_cast hboundR
    -- 2. Good modes: modes `m` with `8 * (|BadL m| + |BadR m|) ≤ Fintype.card HalfSel`.
    let BadL (m : Fin M₂) (ω : HalfSel) : Prop :=
      Sum.inl (Sum.inr (Sum.inl (m, Sum.inl ω))) ∈ S ∨ Sum.inr (Sum.inr (Sum.inl (m, Sum.inl ω))) ∈ S
    let BadR (m : Fin M₂) (ω : HalfSel) : Prop :=
      Sum.inl (Sum.inr (Sum.inl (m, Sum.inr ω))) ∈ S ∨ Sum.inr (Sum.inr (Sum.inl (m, Sum.inr ω))) ∈ S
    let GoodModes : Finset (Fin M₂) :=
      Finset.univ.filter (fun m : Fin M₂ =>
        8 * ((Finset.univ.filter (BadL m)).card + (Finset.univ.filter (BadR m)).card) ≤ Fintype.card HalfSel)
    have hGoodModes_ge : M₂ / 2 ≤ GoodModes.card := by
      let BadModes := Finset.univ \ GoodModes
      -- Each `m ∈ BadModes` contributes at least `|BadL m| + |BadR m|` distinct vertices to `S`!
      let modeSelVerts (m : Fin M₂) : Finset (CommonV T₂ U₁ Sel₂ G₂) :=
        S.filter (fun v => match v with
          | Sum.inl (Sum.inr (Sum.inl s)) => s.1 = m
          | Sum.inr (Sum.inr (Sum.inl s)) => s.1 = m
          | _ => False)
      have hdisjM : Set.PairwiseDisjoint (BadModes : Set (Fin M₂)) modeSelVerts := by
        intro m₁ _ m₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := (Finset.mem_filter.mp hv1).2
        have h2 := (Finset.mem_filter.mp hv2).2
        rcases v with (p | (s | g)) | (q | (s | g)) <;> simp at h1 h2
        · exact hne (h1.symm.trans h2)
        · exact hne (h1.symm.trans h2)
      have hmode_card : ∀ m : Fin M₂,
          (Finset.univ.filter (BadL m)).card + (Finset.univ.filter (BadR m)).card ≤ (modeSelVerts m).card := by
        intro m
        -- Map each `ω ∈ filter (BadL m)` to an actual marked vertex in `modeSelVerts m`, and similarly for `BadR m`.
        let fL (ω : HalfSel) : CommonV T₂ U₁ Sel₂ G₂ :=
          if Sum.inl (Sum.inr (Sum.inl (m, Sum.inl ω))) ∈ S
          then Sum.inl (Sum.inr (Sum.inl (m, Sum.inl ω)))
          else Sum.inr (Sum.inr (Sum.inl (m, Sum.inl ω)))
        let fR (ω : HalfSel) : CommonV T₂ U₁ Sel₂ G₂ :=
          if Sum.inl (Sum.inr (Sum.inl (m, Sum.inr ω))) ∈ S
          then Sum.inl (Sum.inr (Sum.inl (m, Sum.inr ω)))
          else Sum.inr (Sum.inr (Sum.inl (m, Sum.inr ω)))
        have hfL_inj : Function.Injective fL := by
          intro ω₁ ω₂ h; dsimp only [fL] at h
          split_ifs at h <;> first | exact Sum.inl.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))))
                                   | exact Sum.inl.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))
        have hfR_inj : Function.Injective fR := by
          intro ω₁ ω₂ h; dsimp only [fR] at h
          split_ifs at h <;> first | exact Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))))
                                   | exact Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))
        have hfL_sub : (Finset.univ.filter (BadL m)).image fL ⊆ modeSelVerts m := by
          intro v hv; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hv
          have hbad := (Finset.mem_filter.mp hω).2
          dsimp only [fL]; split_ifs with h1
          · exact Finset.mem_filter.mpr ⟨h1, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hbad.resolve_left h1, rfl⟩
        have hfR_sub : (Finset.univ.filter (BadR m)).image fR ⊆ modeSelVerts m := by
          intro v hv; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hv
          have hbad := (Finset.mem_filter.mp hω).2
          dsimp only [fR]; split_ifs with h1
          · exact Finset.mem_filter.mpr ⟨h1, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hbad.resolve_left h1, rfl⟩
        have hdisj_f : Disjoint ((Finset.univ.filter (BadL m)).image fL) ((Finset.univ.filter (BadR m)).image fR) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          obtain ⟨ω₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨ω₂, _, heq⟩ := Finset.mem_image.mp h2
          dsimp only [fL, fR] at heq
          split_ifs at heq <;> first | exact Sum.inr_ne_inl (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj heq))))
                                     | exact Sum.inr_ne_inl (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq))))
        rw [← Finset.card_image_of_injective _ hfL_inj, ← Finset.card_image_of_injective _ hfR_inj,
            ← Finset.card_union_of_disjoint hdisj_f]
        exact Finset.card_le_card (Finset.union_subset hfL_sub hfR_sub)
      have hbad_sum : BadModes.card * Fintype.card HalfSel ≤ 8 * S.card := by
        have h1 : BadModes.card * Fintype.card HalfSel ≤
            ∑ m ∈ BadModes, 8 * ((Finset.univ.filter (BadL m)).card + (Finset.univ.filter (BadR m)).card) := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun m hm => ?_
          have hnot : m ∉ GoodModes := (Finset.mem_sdiff.mp hm).2
          have hgt : Fintype.card HalfSel < 8 * ((Finset.univ.filter (BadL m)).card + (Finset.univ.filter (BadR m)).card) := by
            by_contra hle; push Not at hle
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hle⟩)
          omega
        have h2 : ∑ m ∈ BadModes, 8 * ((Finset.univ.filter (BadL m)).card + (Finset.univ.filter (BadR m)).card) ≤
            8 * S.card := by
          rw [← Finset.mul_sum]
          refine Nat.mul_le_mul_left 8 ?_
          calc ∑ m ∈ BadModes, ((Finset.univ.filter (BadL m)).card + (Finset.univ.filter (BadR m)).card)
              ≤ ∑ m ∈ BadModes, (modeSelVerts m).card := Finset.sum_le_sum fun m _ => hmode_card m
            _ = (BadModes.biUnion modeSelVerts).card := (Finset.card_biUnion hdisjM).symm
            _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun m _ => Finset.filter_subset _ S)
        exact le_trans h1 h2
      have hM_half_le : M₂ * Fintype.card HalfSel ≥ U₂ / 16 := by
        have h1 : M₂ * Fintype.card HalfSel = h₂ * (M₂ * Q₂ ^ 3) := by rw [hHalfSel_card]; ring
        have h2 : 2 * (h₂ * (M₂ * Q₂ ^ 3)) = h₂ * denom := by dsimp [denom]; ring
        have h3 : U₂ = 4 * (T₂ * U₁) := h4TU2
        omega
      have hBad_lt : BadModes.card ≤ M₂ / 2 := by
        by_contra hgt; push Not at hgt
        have h1 : (M₂ / 2 + 1) * Fintype.card HalfSel ≤ BadModes.card * Fintype.card HalfSel :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : M₂ * Fintype.card HalfSel ≤ 2 * ((M₂ / 2 + 1) * Fintype.card HalfSel) := by
          have : M₂ ≤ 2 * (M₂ / 2 + 1) := by omega
          calc M₂ * Fintype.card HalfSel ≤ (2 * (M₂ / 2 + 1)) * Fintype.card HalfSel := Nat.mul_le_mul_right _ this
            _ = 2 * ((M₂ / 2 + 1) * Fintype.card HalfSel) := by ring
        have h3 : U₂ / 16 ≤ 16 * S.card := by omega
        -- Contradiction with `S.card < U₂ / 2^200`!
        have h4 : U₂ / 2 ^ 200 ≤ U₂ / 512 := Nat.div_le_div_left (by norm_num) (by norm_num)
        have hU2_big : 512 ≤ U₂ := by
          have : 2 ^ 11 ≤ U₁ := le_trans (Nat.pow_le_pow_right (by omega) (by decide : 11 ≤ 130)) hU1_ge_pow
          dsimp [U₂]; nlinarith
        omega
      have hpart : GoodModes.card + BadModes.card = M₂ := by
        dsimp [BadModes]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_univ GoodModes; rw [Fintype.card_fin] at this; omega
      omega
    -- 3. Deterministic witness link: if `¬ HasCommonWit π S`, then every `m ∈ GoodModes` has `≥ 2 * k_cell` failed cells!
    have hsub_modefail : ∀ π : Ω_all, ¬ HasCommonWit π S →
        ∀ m ∈ GoodModes, 2 * k_cell ≤ (Finset.univ.filter (fun c : Fin D₂ =>
          ¬ HasBipWitness H₁ ((ML (posGrp m c)).image (π m c).1)
                             ((MR (negGrp m c)).image (π m c).2))).card := by
      intro π hnotWit m hm
      by_contra hlt; push Not at hlt
      let F_set : Finset (Fin D₂) := Finset.univ.filter (fun c : Fin D₂ =>
        ¬ HasBipWitness H₁ ((ML (posGrp m c)).image (π m c).1)
                           ((MR (negGrp m c)).image (π m c).2))
      have hF_le : (F_set.card : ℝ) ≤ 2 * (1 / 2 ^ 42 : ℝ) * (D₂ : ℝ) := by
        have hnat : F_set.card ≤ 2 * k_cell := by change F_set.card < 2 * k_cell at hlt; omega
        have hkcR : (k_cell : ℝ) * (2 ^ 42 : ℝ) = (D₂ : ℝ) := by exact_mod_cast hkcell_eq
        have hnatR : (F_set.card : ℝ) ≤ 2 * (k_cell : ℝ) := by exact_mod_cast hnat
        have : 2 * (1 / 2 ^ 42 : ℝ) * (D₂ : ℝ) = 2 * (k_cell : ℝ) := by rw [← hkcR]; ring
        linarith
      have hBad_frac : 8 * ((Finset.univ.filter (BadL m)).card + (Finset.univ.filter (BadR m)).card) ≤
          Fintype.card ((K × K × K) × Fin h₂) := (Finset.mem_filter.mp hm).2
      obtain ⟨L_m, R_m, c_m, hnotL, hnotR, hcompat, hFcov, hcard_le⟩ :=
        hcover F_set hF_le (BadL m) (BadR m) hBad_frac
      let sL : Sel₂ := (m, Sum.inl (L_m, c_m))
      let sR : Sel₂ := (m, Sum.inr (R_m, c_m))
      let C : Finset Sel₂ := {sL, sR}
      have hL_le : (supp L_m.1).card ≤ 3 * D₂ / 4 := le_trans (Finset.card_le_card Finset.subset_union_left) hcard_le
      have hR_le : (supp R_m.1).card ≤ 3 * D₂ / 4 := le_trans (Finset.card_le_card Finset.subset_union_right) hcard_le
      have hC_cov : F_set ⊆ C.biUnion (cfgOf π).selSupp := by
        intro c hc
        rcases Finset.mem_union.mp (hFcov hc) with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨sL, by simp [C], h1⟩
        · exact Finset.mem_biUnion.mpr ⟨sR, by simp [C], h2⟩
      have hcell_wit : ∀ c : Fin D₂, c ∉ C.biUnion (cfgOf π).selSupp →
          ∃ W : Finset (Fin U₁ ⊕ Fin U₁),
            Maximal (fun t : Finset _ => (cellGraph (cfgOf π) m c).IsIndepSet (t : Set _)) W ∧
            (∃ u : Fin U₁, Sum.inl u ∈ W) ∧ (∃ u : Fin U₁, Sum.inr u ∈ W) ∧
            (∀ u : Fin U₁, Sum.inl u ∈ W → Sum.inl (Sum.inl (posGrp m c, u)) ∉ S) ∧
            (∀ u : Fin U₁, Sum.inr u ∈ W → Sum.inr (Sum.inl (negGrp m c, u)) ∉ S) := by
        intro c hc_uncov
        have hhas : HasBipWitness H₁ ((ML (posGrp m c)).image (π m c).1) ((MR (negGrp m c)).image (π m c).2) := by
          by_contra hno
          exact hc_uncov (hC_cov (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hno⟩))
        obtain ⟨W, hWmax, hWboth, hWavoid⟩ :=
          placedCellGraph_witness_of_hasBipWitness (cfgOf π) hinduced H₁ π rfl S m c hhas
        exact ⟨W, hWmax, hWboth.1, hWboth.2, hWavoid.1, hWavoid.2⟩
      let W (c : Fin D₂) : Finset (Fin U₁ ⊕ Fin U₁) :=
        if h : c ∉ C.biUnion (cfgOf π).selSupp then Classical.choose (hcell_wit c h) else ∅
      have hWit := commonGraph_witness_of_cover (cfgOf π) m S C ⟨sL, by simp [C]⟩
        (fun s hs => by simp only [C, Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> rfl)
        ?_ ?_ W
        (fun c hc => by dsimp [W]; simp only [hc]; exact (Classical.choose_spec (hcell_wit c hc)).1)
        (fun c hc => by dsimp [W]; simp only [hc]; exact ⟨(Classical.choose_spec (hcell_wit c hc)).2.1, (Classical.choose_spec (hcell_wit c hc)).2.2.1⟩)
        (fun c hc => by dsimp [W]; simp only [hc]; exact (Classical.choose_spec (hcell_wit c hc)).2.2.2)
        ?_
      · exact hnotWit hWit
      · -- Pairwise non-conflicting in `C = {sL, sR}`
        intro s₁ hs1 s₂ hs2 hconf
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
        rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
        · rcases hconf with h1 | h2 | h3
          · exact h1 hL_le
          · exact h2 hL_le
          · exact h3 (Or.inl rfl)
        · rcases hconf with h1 | h2 | h3
          · exact h1 hL_le
          · exact h2 hR_le
          · exact h3 (Or.inr ⟨hcompat, hcard_le⟩)
        · rcases hconf with h1 | h2 | h3
          · exact h1 hR_le
          · exact h2 hL_le
          · exact h3 (Or.inr ⟨hcompat, hcard_le⟩)
        · rcases hconf with h1 | h2 | h3
          · exact h1 hR_le
          · exact h2 hR_le
          · exact h3 (Or.inl rfl)
      · -- Both `sL` and `sR` unmarked on both sides
        intro s hs
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · dsimp only [BadL] at hnotL; push Not at hnotL; exact hnotL
        · dsimp only [BadR] at hnotR; push Not at hnotR; exact hnotR
      · -- Every unchosen selector `s` of mode `m` conflicts symmetrically with `sL` or `sR`!
        intro s hsm hs_notC
        rcases s with ⟨ms, (ω | ω)⟩
        · dsimp only [cfgOf] at hsm; subst hsm
          have hne : (ms, Sum.inl ω) ≠ sL := fun h => hs_notC (by simp [C, h])
          refine Or.inl ⟨sL, by simp [C], Or.inr (Or.inr ?_), Or.inr (Or.inr ?_)⟩
          · intro hc; rcases hc with heq | hfalse
            · exact hne (Prod.ext rfl (htoMaskSel_inj heq))
            · exact hfalse
          · intro hc; rcases hc with heq | hfalse
            · exact hne (Prod.ext rfl (htoMaskSel_inj heq.symm))
            · exact hfalse
        · dsimp only [cfgOf] at hsm; subst hsm
          have hne : (ms, Sum.inr ω) ≠ sR := fun h => hs_notC (by simp [C, h])
          refine Or.inl ⟨sR, by simp [C], Or.inr (Or.inr ?_), Or.inr (Or.inr ?_)⟩
          · intro hc; rcases hc with heq | hfalse
            · exact hne (Prod.ext rfl (htoMaskSel_inj heq))
            · exact hfalse
          · intro hc; rcases hc with heq | hfalse
            · exact hne (Prod.ext rfl (htoMaskSel_inj heq.symm))
            · exact hfalse
    -- 4. Apply `section9_multi_mode_placement_fail_prob_le` and simplify the exponential to `exp(-4 * U₂)`.
    let B₁ : ℝ := Real.exp (-(U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4))
    have hsec9 := section9_multi_mode_placement_fail_prob_le posGrp negGrp hpos_inj hneg_inj H₁
      hp1_0 hp1_1 hmu1 (le_of_lt (Real.exp_pos _)) hH₁_prob ML MR k_cell hheavy GoodModes
    have hfilt_le : (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) ≤
        ((Finset.univ.filter (fun π : Ω_all => ∀ m ∈ GoodModes, 2 * k_cell ≤ (Finset.univ.filter (fun c : Fin D₂ =>
          ¬ HasBipWitness H₁ ((ML (posGrp m c)).image (π m c).1)
                             ((MR (negGrp m c)).image (π m c).2))).card)).card : ℝ) := by
      have h1 : (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) =
          ((Finset.univ.filter (fun π : Ω_all => ¬ HasCommonWit π S)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun π _ => by split_ifs <;> simp
      rw [h1]
      exact_mod_cast Finset.card_le_card fun π hπ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ π, hsub_modefail π (Finset.mem_filter.mp hπ).2⟩
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω_all : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω_all)
    have hle1 : (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) / (Fintype.card Ω_all : ℝ) ≤
        ((2 : ℝ) ^ D₂ * (2 * B₁) ^ k_cell) ^ GoodModes.card :=
      le_trans (div_le_div_of_nonneg_right hfilt_le (le_of_lt hΩ_pos)) hsec9
    -- Bound `(2^D₂ * (2 * B₁)^k_cell)^GoodModes.card ≤ exp(-4 * U₂)`.
    set E₁ : ℝ := (U₁ : ℝ) / (2 ^ 110 * (L_D1 : ℝ) ^ 4)
    have hE1_big : (2 ^ 50 : ℝ) ≤ E₁ := by
      dsimp [E₁]; rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hU1_big
    have h2B1 : 2 * B₁ ≤ Real.exp (-(E₁ / 2)) := by
      have h2e : (2 : ℝ) ≤ Real.exp (E₁ / 2) := by
        have : (1 : ℝ) ≤ E₁ / 2 := by linarith
        linarith [Real.add_one_le_exp (E₁ / 2)]
      calc 2 * B₁ ≤ Real.exp (E₁ / 2) * Real.exp (-E₁) := by
            have hB1 : B₁ = Real.exp (-E₁) := by dsimp [B₁, E₁]; rw [neg_div]
            rw [hB1]
            exact mul_le_mul_of_nonneg_right h2e (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(E₁ / 2)) := by rw [← Real.exp_add]; congr 1; ring
    have hbase : (2 : ℝ) ^ D₂ * (2 * B₁) ^ k_cell ≤ Real.exp (-((k_cell : ℝ) * E₁ / 4)) := by
      have h2D : (2 : ℝ) ^ D₂ ≤ Real.exp (D₂ : ℝ) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ D₂ ≤ (Real.exp 1) ^ D₂ := pow_le_pow_left₀ (by norm_num) h2e D₂
          _ = Real.exp (D₂ : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hD_le : (D₂ : ℝ) ≤ (k_cell : ℝ) * E₁ / 4 := by
        have hkcR : (k_cell : ℝ) * (2 ^ 42 : ℝ) = (D₂ : ℝ) := by exact_mod_cast hkcell_eq
        rw [← hkcR]
        have hnn : (0 : ℝ) ≤ (k_cell : ℝ) := Nat.cast_nonneg _
        have h4 : (2 ^ 42 : ℝ) ≤ E₁ / 4 := by linarith
        calc (k_cell : ℝ) * (2 ^ 42 : ℝ) ≤ (k_cell : ℝ) * (E₁ / 4) := mul_le_mul_of_nonneg_left h4 hnn
          _ = (k_cell : ℝ) * E₁ / 4 := by ring
      calc (2 : ℝ) ^ D₂ * (2 * B₁) ^ k_cell
          ≤ Real.exp (D₂ : ℝ) * (Real.exp (-(E₁ / 2))) ^ k_cell :=
            mul_le_mul h2D (pow_le_pow_left₀ (by positivity) h2B1 k_cell) (by positivity) (le_of_lt (Real.exp_pos _))
        _ = Real.exp ((D₂ : ℝ) - (k_cell : ℝ) * E₁ / 2) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-((k_cell : ℝ) * E₁ / 4)) := Real.exp_le_exp.mpr (by linarith)
    have hpow_le : ((2 : ℝ) ^ D₂ * (2 * B₁) ^ k_cell) ^ GoodModes.card ≤ Real.exp (-4 * (U₂ : ℝ)) := by
      calc ((2 : ℝ) ^ D₂ * (2 * B₁) ^ k_cell) ^ GoodModes.card
          ≤ (Real.exp (-((k_cell : ℝ) * E₁ / 4))) ^ GoodModes.card :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ = Real.exp (-((GoodModes.card : ℝ) * ((k_cell : ℝ) * E₁ / 4))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-4 * (U₂ : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hGM_R : (M₂ : ℝ) / 2 ≤ (GoodModes.card : ℝ) := by
              have hM2_even : M₂ = 2 * (M₂ / 2) := by
                have : 2 ^ 1 ∣ M₂ := hM2_eq ▸ Nat.pow_dvd_pow 2 (by omega)
                omega
              have hnat : M₂ ≤ 2 * GoodModes.card := by omega
              have hR : (M₂ : ℝ) ≤ 2 * (GoodModes.card : ℝ) := by exact_mod_cast hnat
              linarith
            have hkcR : (k_cell : ℝ) * (2 ^ 42 : ℝ) = (D₂ : ℝ) := by exact_mod_cast hkcell_eq
            have hU2_R : (U₂ : ℝ) = 64 * (D₂ : ℝ) * (U₁ : ℝ) := by
              have : U₂ = 64 * D₂ * U₁ := by dsimp [U₂]; rw [show T₂ = 16 * D₂ from hT2_eq]; ring
              exact_mod_cast this
            have hM2_R : (2 ^ 166 : ℝ) * (L_D1 : ℝ) ^ 6 ≤ (M₂ : ℝ) := by exact_mod_cast hM2_ge
            have hLD1_ge2 : (4 : ℝ) ≤ (L_D1 : ℝ) ^ 2 := by
              have : 4 ≤ L_D1 ^ 2 := by nlinarith
              exact_mod_cast this
            have h4U2 : 4 * (U₂ : ℝ) ≤ (M₂ : ℝ) / 2 * ((k_cell : ℝ) * E₁ / 4) := by
              have heq : (M₂ : ℝ) / 2 * ((k_cell : ℝ) * E₁ / 4) =
                  ((M₂ : ℝ) / ((2 ^ 161 : ℝ) * (L_D1 : ℝ) ^ 4)) * (U₂ : ℝ) := by
                dsimp [E₁]
                rw [hU2_R, ← hkcR]
                have hLD_ne : (L_D1 : ℝ) ≠ 0 := by positivity
                field_simp; ring
              rw [heq]
              have hcoef : (4 : ℝ) ≤ (M₂ : ℝ) / ((2 ^ 161 : ℝ) * (L_D1 : ℝ) ^ 4) := by
                rw [le_div_iff₀ (by positivity)]
                have h1 : 4 * ((2 ^ 161 : ℝ) * (L_D1 : ℝ) ^ 4) ≤ (2 ^ 166 : ℝ) * (L_D1 : ℝ) ^ 6 := by
                  have h4_le : (4 : ℝ) * (2 ^ 161 : ℝ) ≤ (2 ^ 166 : ℝ) := by norm_num
                  have hpow4_6 : (L_D1 : ℝ) ^ 4 ≤ (L_D1 : ℝ) ^ 6 := by
                    have h1L : (1 : ℝ) ≤ (L_D1 : ℝ) ^ 2 := by linarith
                    calc (L_D1 : ℝ) ^ 4 = (L_D1 : ℝ) ^ 4 * 1 := by ring
                      _ ≤ (L_D1 : ℝ) ^ 4 * (L_D1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1L (by positivity)
                      _ = (L_D1 : ℝ) ^ 6 := by ring
                  calc 4 * ((2 ^ 161 : ℝ) * (L_D1 : ℝ) ^ 4)
                      = (4 * (2 ^ 161 : ℝ)) * (L_D1 : ℝ) ^ 4 := by ring
                    _ ≤ (2 ^ 166 : ℝ) * (L_D1 : ℝ) ^ 6 :=
                        mul_le_mul h4_le hpow4_6 (by positivity) (by positivity)
                exact le_trans h1 hM2_R
              exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg U₂)
            have hstep : (M₂ : ℝ) / 2 * ((k_cell : ℝ) * E₁ / 4) ≤ (GoodModes.card : ℝ) * ((k_cell : ℝ) * E₁ / 4) :=
              mul_le_mul_of_nonneg_right hGM_R (by positivity)
            linarith
    exact le_trans hle1 hpow_le
  -- 5. Union bound over ALL `S ∈ SmallSets = {S : Finset (CommonV ...) | S.card < U₂ / 2^200}`!
  let SmallSets := Finset.univ.filter (fun S : Finset (CommonV T₂ U₁ Sel₂ G₂) => S.card < U₂ / 2 ^ 200)
  have hsum_lt : ∑ π : Ω_all, (∑ S ∈ SmallSets, if HasCommonWit π S then (0 : ℝ) else 1) <
      (Fintype.card Ω_all : ℝ) * 1 := by
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω_all : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω_all)
    rw [mul_one, ← div_lt_one hΩ_pos, Finset.sum_comm, Finset.sum_div]
    have hcard_small : (SmallSets.card : ℝ) ≤ Real.exp (2 * (U₂ : ℝ)) := by
      have h1 : SmallSets.card ≤ Fintype.card (Finset (CommonV T₂ U₁ Sel₂ G₂)) := Finset.card_le_univ _
      have h2 : Fintype.card (Finset (CommonV T₂ U₁ Sel₂ G₂)) = 2 ^ (2 * U₂) := by
        rw [Fintype.card_finset, Fintype.card_sum, hSide_card, two_mul]
      have h3 : (SmallSets.card : ℝ) ≤ (2 : ℝ) ^ (2 * U₂) := by exact_mod_cast (h2 ▸ h1)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (SmallSets.card : ℝ) ≤ (2 : ℝ) ^ (2 * U₂) := h3
        _ ≤ (Real.exp 1) ^ (2 * U₂) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp (2 * (U₂ : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hU2_posR : (0 : ℝ) < (U₂ : ℝ) := by
      have : 1 ≤ U₂ := Nat.mul_pos (Nat.mul_pos (by decide) hT2_pos) (le_trans (by decide : 1 ≤ 2 ^ 130) hU1_ge_pow)
      exact_mod_cast this
    calc ∑ S ∈ SmallSets, (∑ π : Ω_all, if HasCommonWit π S then (0 : ℝ) else 1) / (Fintype.card Ω_all : ℝ)
        ≤ ∑ _S ∈ SmallSets, Real.exp (-4 * (U₂ : ℝ)) :=
          Finset.sum_le_sum fun S hS => hS_fail S (Finset.mem_filter.mp hS).2
      _ = (SmallSets.card : ℝ) * Real.exp (-4 * (U₂ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (2 * (U₂ : ℝ)) * Real.exp (-4 * (U₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_small (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-2 * (U₂ : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  obtain ⟨π₀, hπ₀⟩ := exists_of_sum_lt hsum_lt
  refine ⟨HOf π₀, hdet_i π₀, ?_⟩
  intro S hS_card
  let S' : Finset (CommonV T₂ U₁ Sel₂ G₂) := S.map eV.symm.toEmbedding
  have hS'_mem : S' ∈ SmallSets := Finset.mem_filter.mpr ⟨Finset.mem_univ S', by rwa [Finset.card_map]⟩
  have hwit : HasCommonWit π₀ S' := by
    by_contra hno
    have hge1 : (1 : ℝ) ≤ ∑ T ∈ SmallSets, if HasCommonWit π₀ T then (0 : ℝ) else 1 := by
      calc (1 : ℝ) = if HasCommonWit π₀ S' then (0 : ℝ) else 1 := by simp only [hno, ↓reduceIte]
        _ ≤ ∑ T ∈ SmallSets, if HasCommonWit π₀ T then (0 : ℝ) else 1 :=
          Finset.single_le_sum (f := fun T => if HasCommonWit π₀ T then (0 : ℝ) else 1) (fun T _ => by split_ifs <;> norm_num) hS'_mem
    exact not_le_of_gt hπ₀ hge1
  obtain ⟨I', hI'max, hI'avoid, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hwit
  refine ⟨I'.map eV.toEmbedding, ?_, ?_,
    ⟨eSide x, Finset.mem_map.mpr ⟨Sum.inl x, hx, rfl⟩⟩,
    ⟨eSide y, Finset.mem_map.mpr ⟨Sum.inr y, hy, rfl⟩⟩⟩
  · refine ⟨?_, ?_⟩
    · intro u hu v hv huv hadj
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact hI'max.1 hu' hv' (fun h => huv (by rw [h])) ((heV_adj π₀ u' v').mp hadj)
    · intro t ht hsub u hu
      have hte : (commonGraph (cfgOf π₀)).IsIndepSet ((t.map eV.symm.toEmbedding : Finset _) : Set _) := by
        intro a ha b hb hab hadj
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
        exact ht ha' hb' (fun h => hab (by rw [h]))
          (by simpa [eV] using (heV_adj π₀ (eV.symm a') (eV.symm b')).mpr hadj)
      have hsub' : I' ⊆ t.map eV.symm.toEmbedding := fun a ha =>
        Finset.mem_map.mpr ⟨eV a, hsub (Finset.mem_map.mpr ⟨a, ha, rfl⟩), eV.symm_apply_apply a⟩
      exact Finset.mem_map.mpr ⟨eV.symm u, hI'max.2 hte hsub' (Finset.mem_map.mpr ⟨u, hu, rfl⟩), eV.apply_symm_apply u⟩
  · intro v hv hmem
    obtain ⟨w, hwI, rfl⟩ := Finset.mem_map.mp hv
    exact hI'avoid w hwI (Finset.mem_map.mpr ⟨eV w, hmem, eV.symm_apply_apply w⟩)


set_option maxRecDepth 8000 in
open Classical in
/-- Stage 1 → Stage 2 Fixed-Order Theorem (Sections 12–14 of Paper):
Given `L` with `2^32 ≤ Nat.clog 2 L`, `L / 2 ≤ L₀ ≤ L`, and a Stage 1 graph `H₁` on `Fin U₁`
(`U₁ = 4 * stage1T L * (3 * 2^L₀)`) satisfying the exact conclusion of `stage1_graph_exists_of_stage0`,
there exists a fixed bipartite graph `H₂` on `Fin U₂` (`U₂ = 4 * stage2T L * U₁`) such that:
1. Every maximal independent set of `bipGraph H₂` has size `≥ U₂ / 2^20`.
2. Every subset `S ⊆ Fin U₂ ⊕ Fin U₂` of size `< U₂ / 2^200` is disjoint from some maximal
   independent set `I` of `bipGraph H₂` meeting both sides. -/
theorem stage2_fixed_order_exists_of_stage1 {L₀ L : ℕ} (hL : 2 ^ 32 ≤ Nat.clog 2 L)
    (hL₀_ge : L / 2 ≤ L₀) (_hL₀_le : L₀ ≤ L)
    (H₁ : Fin (4 * stage1T L * (3 * 2 ^ L₀)) → Fin (4 * stage1T L * (3 * 2 ^ L₀)) → Prop)
    (hH₁_i : ∀ I : Finset (Fin (4 * stage1T L * (3 * 2 ^ L₀)) ⊕ Fin (4 * stage1T L * (3 * 2 ^ L₀))),
      Maximal (fun t : Finset _ => (bipGraph H₁).IsIndepSet (t : Set _)) I →
      (4 * stage1T L * (3 * 2 ^ L₀)) / 2048 ≤ I.card)
    (hH₁_prob : ∑ ML : Finset (Fin (4 * stage1T L * (3 * 2 ^ L₀))),
      ∑ MR : Finset (Fin (4 * stage1T L * (3 * 2 ^ L₀))),
      bernoulliWeight (1 / (2 ^ 120 : ℝ)) ML * bernoulliWeight (1 / (2 ^ 120 : ℝ)) MR *
      (if HasBipWitness H₁ ML MR then (0 : ℝ) else 1) ≤
      Real.exp (-((4 * stage1T L * (3 * 2 ^ L₀) : ℕ) : ℝ) / (2 ^ 110 * (stage1LD L : ℝ) ^ 4))) :
    let U₁ := 4 * stage1T L * (3 * 2 ^ L₀)
    let U₂ := 4 * stage2T L * U₁
    ∃ H₂ : Fin U₂ → Fin U₂ → Prop,
      (∀ I : Finset (Fin U₂ ⊕ Fin U₂),
        Maximal (fun t : Finset _ => (bipGraph H₂).IsIndepSet (t : Set _)) I →
        U₂ / 2 ^ 20 ≤ I.card) ∧
      (∀ S : Finset (Fin U₂ ⊕ Fin U₂), S.card < U₂ / 2 ^ 200 →
        ∃ I : Finset (Fin U₂ ⊕ Fin U₂),
          Maximal (fun t : Finset _ => (bipGraph H₂).IsIndepSet (t : Set _)) I ∧
          (∀ v ∈ I, v ∉ S) ∧
          (∃ x : Fin U₂, Sum.inl x ∈ I) ∧ (∃ y : Fin U₂, Sum.inr y ∈ I)) := by
  have ⟨hL24, hR2_even, hR2_ge, hKD2_ge, hD2_eq, hT2_eq, hM2_ge, _, hQ_exp⟩ :=
    stage2_param_arith hL
  have hL16 : 2 ^ 16 ≤ L := le_trans (by norm_num) hL24
  have ⟨_, _, hLD1_ge, hD1_eq, hT1_eq, _, _⟩ := stage1_param_arith hL16
  have hU1_ge_L0 : 2 ^ L₀ ≤ 4 * stage1T L * (3 * 2 ^ L₀) := by
    have hT1_pos : 1 ≤ stage1T L := Nat.one_le_two_pow
    have h1 : 2 ^ L₀ ≤ 3 * 2 ^ L₀ := by omega
    have h2 : 3 * 2 ^ L₀ ≤ 4 * stage1T L * (3 * 2 ^ L₀) := by
      have : 1 ≤ 4 * stage1T L := by omega
      calc 3 * 2 ^ L₀ = 1 * (3 * 2 ^ L₀) := by ring
        _ ≤ (4 * stage1T L) * (3 * 2 ^ L₀) := Nat.mul_le_mul_right _ this
    exact le_trans h1 h2
  have hU1_ge_130 : 2 ^ 130 ≤ 4 * stage1T L * (3 * 2 ^ L₀) :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hU1_ge_L0
  have hLD4_le : 2 ^ 30 * (stage1LD L) ^ 4 ≤ 2 ^ stage1LD L := by
    have hind : ∀ n : ℕ, 124 ≤ n → 2 ^ 30 * n ^ 4 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
          have h1 : 124 * m ^ 3 ≤ m ^ 4 := by
            calc 124 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
              _ = m ^ 4 := by ring
          have h2 : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
          have h3 : m ^ 2 ≤ m ^ 3 := by
            calc m ^ 2 = m ^ 2 * 1 := by ring
              _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ (by omega)
              _ = m ^ 3 := by ring
          have h5 : m ≤ m ^ 2 := by
            calc m = m * 1 := by ring
              _ ≤ m * m := Nat.mul_le_mul_left _ (by omega)
              _ = m ^ 2 := by ring
          omega
        calc 2 ^ 30 * (m + 1) ^ 4 ≤ 2 ^ 30 * (2 * m ^ 4) := Nat.mul_le_mul_left _ h4
          _ = 2 * (2 ^ 30 * m ^ 4) := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
    exact hind (stage1LD L) hLD1_ge
  have hU1_big : 2 ^ 50 * (2 ^ 110 * (stage1LD L) ^ 4) ≤ 4 * stage1T L * (3 * 2 ^ L₀) := by
    have hU0_big : 2 ^ 130 ≤ 3 * 2 ^ L₀ := by
      have : 2 ^ 130 ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h1 : 4 * stage1T L * (3 * 2 ^ L₀) = 64 * 2 ^ stage1LD L * (3 * 2 ^ L₀) := by
      rw [hT1_eq, hD1_eq]; ring
    rw [h1]
    have h2 : 2 ^ 130 * (2 ^ 30 * (stage1LD L) ^ 4) ≤ (3 * 2 ^ L₀) * 2 ^ stage1LD L :=
      Nat.mul_le_mul hU0_big hLD4_le
    calc 2 ^ 50 * (2 ^ 110 * (stage1LD L) ^ 4)
        = 2 ^ 130 * (2 ^ 30 * (stage1LD L) ^ 4) := by ring
      _ ≤ (3 * 2 ^ L₀) * 2 ^ stage1LD L := h2
      _ = 1 * (2 ^ stage1LD L * (3 * 2 ^ L₀)) := by ring
      _ ≤ 64 * (2 ^ stage1LD L * (3 * 2 ^ L₀)) := Nat.mul_le_mul_right _ (by omega)
      _ = 64 * 2 ^ stage1LD L * (3 * 2 ^ L₀) := by ring
  have h2MQ3_le_U1 : 2 * stage2M L * (stage2Q L) ^ 3 ≤ 4 * stage1T L * (3 * 2 ^ L₀) := by
    have hpow_eq : 2 * stage2M L * (stage2Q L) ^ 3 = 2 ^ (1 + stage2R L + 3 * stage2D L) := by
      unfold stage2M stage2Q
      rw [show (2 : ℕ) * 2 ^ stage2R L = 2 ^ (1 + stage2R L) by rw [pow_add, pow_one], ← pow_mul, ← pow_add, mul_comm (stage2D L) 3]
    rw [hpow_eq]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hU1_ge_L0
  obtain ⟨posGrp, negGrp, hpos_inj, hneg_inj, hinduced⟩ :=
    stripMatching_exists (stage2R L) hR2_even (by omega)
  exact stage2_fixed_order_core (kD2 := stage2K L - 4)
    hR2_ge hKD2_ge hD2_eq hT2_eq rfl rfl hM2_ge hLD1_ge hU1_ge_130 hU1_big h2MQ3_le_U1
    posGrp negGrp hpos_inj hneg_inj hinduced H₁ hH₁_i hH₁_prob

/-! ## Section 14: Twin Padding, `BipartiteThm1`, and Unconditional Prize Corollaries -/

/-- Exact `BipartiteThm1` statement matching `JSP000496_Part2Closure.lean`. -/
def BipartiteThm1 : Prop :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ u₀ : ℕ, ∀ u ≥ u₀,
    ∃ H : SimpleGraph (Fin u ⊕ Fin u),
      (∀ x y : Fin u, ¬ H.Adj (Sum.inl x) (Sum.inl y)) ∧
      (∀ x y : Fin u, ¬ H.Adj (Sum.inr x) (Sum.inr y)) ∧
      AllMaximalCliquesAtLeast Hᶜ (a * (u : ℝ)) ∧
      b * (u : ℝ) ≤ (Hᶜ.cliqueTransversalNumber : ℝ)

/-- Surjective twin-padding (`comap`) lemma for bipartite graphs:
pads a balanced bipartite graph `H₂` on `Fin U₂` to `Fin u` (`1 ≤ U₂ ≤ u`) preserving
bipartiteness, minimum maximal-clique size of `Hᶜ`, and clique transversal number of `Hᶜ`. -/
lemma twin_pad_bipartite {U₂ u a_min b_min : ℕ} (hU₂_pos : 1 ≤ U₂) (hle : U₂ ≤ u)
    (H₂ : Fin U₂ → Fin U₂ → Prop)
    (hi : ∀ I : Finset (Fin U₂ ⊕ Fin U₂),
      Maximal (fun t : Finset _ => (bipGraph H₂).IsIndepSet (t : Set _)) I → a_min ≤ I.card)
    (havoid : ∀ S : Finset (Fin U₂ ⊕ Fin U₂), S.card < b_min →
      ∃ I : Finset (Fin U₂ ⊕ Fin U₂),
        Maximal (fun t : Finset _ => (bipGraph H₂).IsIndepSet (t : Set _)) I ∧
        (∀ v ∈ I, v ∉ S) ∧
        (∃ x : Fin U₂, Sum.inl x ∈ I) ∧ (∃ y : Fin U₂, Sum.inr y ∈ I)) :
    ∃ H : SimpleGraph (Fin u ⊕ Fin u),
      (∀ x y : Fin u, ¬ H.Adj (Sum.inl x) (Sum.inl y)) ∧
      (∀ x y : Fin u, ¬ H.Adj (Sum.inr x) (Sum.inr y)) ∧
      AllMaximalCliquesAtLeast Hᶜ (a_min : ℝ) ∧
      (b_min : ℝ) ≤ (Hᶜ.cliqueTransversalNumber : ℝ) := by
  classical
  let proj : Fin u → Fin U₂ := fun i => ⟨min i.1 (U₂ - 1), by omega⟩
  have hproj_surj : Function.Surjective proj := fun y =>
    ⟨⟨y.1, by omega⟩, Fin.ext (by dsimp [proj]; omega)⟩
  let pad : Fin u ⊕ Fin u → Fin U₂ ⊕ Fin U₂ := Sum.map proj proj
  have hpad_surj : Function.Surjective pad := Sum.map_surjective.mpr ⟨hproj_surj, hproj_surj⟩
  let H : SimpleGraph (Fin u ⊕ Fin u) := (bipGraph H₂).comap pad
  refine ⟨H, fun x y => by simp [H, pad, bipGraph], fun x y => by simp [H, pad, bipGraph], ?_, ?_⟩
  · -- `AllMaximalCliquesAtLeast Hᶜ a_min`
    rintro k ⟨I, hI_clique, rfl⟩
    have hI_indep : Maximal (fun t : Finset _ => H.IsIndepSet (t : Set _)) I :=
      (maximal_clique_compl_iff H I).mp hI_clique
    let J : Finset (Fin U₂ ⊕ Fin U₂) := I.image pad
    have hJ_max : Maximal (fun t : Finset _ => (bipGraph H₂).IsIndepSet (t : Set _)) J := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb _ hadj
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        have hne : x ≠ y := fun h => by subst h; exact (bipGraph H₂).loopless.irrefl _ hadj
        exact hI_indep.1 hx hy hne hadj
      · intro t ht hsub w hw
        obtain ⟨z, rfl⟩ := hpad_surj w
        have hzI : z ∈ I := by
          refine hI_indep.2 ?_ (Finset.subset_insert z I) (Finset.mem_insert_self z I)
          intro a ha b hb hab hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          have hne_pad : pad a ≠ pad b := fun h => by
            change (bipGraph H₂).Adj (pad a) (pad b) at hadj
            rw [h] at hadj; exact (bipGraph H₂).loopless.irrefl _ hadj
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact hab rfl
          · exact ht hw (hsub (Finset.mem_image_of_mem pad hb)) hne_pad hadj
          · exact ht (hsub (Finset.mem_image_of_mem pad ha)) hw hne_pad hadj
          · exact hI_indep.1 ha hb hab hadj
        exact Finset.mem_image_of_mem pad hzI
    exact_mod_cast le_trans (hi J hJ_max) Finset.card_image_le
  · -- `b_min ≤ Hᶜ.cliqueTransversalNumber`
    have htau : b_min ≤ Hᶜ.cliqueTransversalNumber := by
      refine cliqueTransversalNumber_ge_of_avoid fun T hT => ?_
      let S : Finset (Fin U₂ ⊕ Fin U₂) := T.image pad
      have hS_lt : S.card < b_min := lt_of_le_of_lt Finset.card_image_le hT
      obtain ⟨J, hJmax, hJavoid, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := havoid S hS_lt
      let I : Finset (Fin u ⊕ Fin u) := Finset.univ.filter (fun z => pad z ∈ J)
      have hI_max : Maximal (fun t : Finset _ => H.IsIndepSet (t : Set _)) I := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb _ hadj
          have hne_pad : pad a ≠ pad b := fun h => by
            change (bipGraph H₂).Adj (pad a) (pad b) at hadj
            rw [h] at hadj; exact (bipGraph H₂).loopless.irrefl _ hadj
          exact hJmax.1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne_pad hadj
        · intro t ht hsub z hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
          refine hJmax.2 ?_ (Finset.subset_insert (pad z) J) (Finset.mem_insert_self (pad z) J)
          intro a ha b hb hab hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact hab rfl
          · obtain ⟨w, rfl⟩ := hpad_surj b
            have hwI : w ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hb⟩
            exact ht hz (hsub hwI) (fun h => hab (by rw [h])) hadj
          · obtain ⟨w, rfl⟩ := hpad_surj a
            have hwI : w ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩
            exact ht (hsub hwI) hz (fun h => hab (by rw [h])) hadj
          · exact hJmax.1 ha hb hab hadj
      have hI_big : 2 ≤ I.card := by
        obtain ⟨zx, hzx⟩ := hpad_surj (Sum.inl x₀)
        obtain ⟨zy, hzy⟩ := hpad_surj (Sum.inr y₀)
        have hzxI : zx ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ zx, hzx.symm ▸ hx₀⟩
        have hzyI : zy ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ zy, hzy.symm ▸ hy₀⟩
        have hne : zx ≠ zy := fun h => by
          subst h; exact Sum.inl_ne_inr (hzx.symm.trans hzy)
        have hsub : ({zx, zy} : Finset _) ⊆ I := Finset.insert_subset hzxI (Finset.singleton_subset_iff.mpr hzyI)
        have hpair : ({zx, zy} : Finset _).card = 2 := Finset.card_pair hne
        exact hpair ▸ Finset.card_le_card hsub
      refine ⟨I, ⟨(maximal_clique_compl_iff H I).mpr hI_max, hI_big⟩, fun v hvI hvT => ?_⟩
      exact hJavoid (pad v) (Finset.mem_filter.mp hvI).2 (Finset.mem_image_of_mem pad hvT)
    exact_mod_cast htau

private lemma dyadic_align_nat (k2 k1 l0 : ℕ) :
    4 * 2 ^ k2 * (4 * 2 ^ k1 * (3 * 2 ^ l0)) = 3 * 2 ^ (4 + (k2 + k1 + l0)) := by
  have h44 : (4 : ℕ) * 4 = 2 ^ 4 := by decide
  calc 4 * 2 ^ k2 * (4 * 2 ^ k1 * (3 * 2 ^ l0))
      = 3 * ((4 * 4) * (2 ^ k2 * 2 ^ k1 * 2 ^ l0)) := by ring
    _ = 3 * (2 ^ 4 * 2 ^ (k2 + k1 + l0)) := by rw [h44, ← pow_add, ← pow_add]
    _ = 3 * 2 ^ (4 + (k2 + k1 + l0)) := by rw [← pow_add]

set_option maxRecDepth 8000 in
open Classical in
/-- **Main Bridge Theorem (`stage0_base_graph_exists` → `BipartiteThm1`)**:
Takes ANY Stage 0 base graph family matching the exact signature of `stage0_base_graph_exists`
and produces the complete all-orders bipartite Theorem 1 (`BipartiteThm1`) via Stage 0 → Stage 1
→ Stage 2 → Twin Padding. -/
theorem bipartite_thm1_of_stage0
    (hStage0 : ∀ (L : ℕ), 64 ≤ L →
      let U₀ := 3 * 2 ^ L
      ∃ H₀ : Fin U₀ → Fin U₀ → Prop,
        (∀ I : Finset (Fin U₀ ⊕ Fin U₀),
          Maximal (fun t : Finset _ => (bipGraph H₀).IsIndepSet (t : Set _)) I →
          U₀ / 6 ≤ I.card) ∧
        (∑ ML : Finset (Fin U₀), ∑ MR : Finset (Fin U₀),
          bernoulliWeight (1 / (2 ^ 60 : ℝ)) ML * bernoulliWeight (1 / (2 ^ 60 : ℝ)) MR *
          (if HasBipWitness H₀ ML MR then (0 : ℝ) else 1)) ≤
          Real.exp (-(U₀ : ℝ) / (2 ^ 26 * (L : ℝ) ^ 4))) :
    BipartiteThm1 := by
  have hu0_exists : ∃ u₀ : ℕ, 0 < u₀ ∧ ∀ u ≥ u₀, 2 ^ 32 ≤ Nat.clog 2 (Nat.log 2 u) := by
    have hgen : ∀ N : ℕ, ∃ u₀ : ℕ, 0 < u₀ ∧ ∀ u ≥ u₀, N ≤ Nat.clog 2 (Nat.log 2 u) := by
      intro N
      refine ⟨2 ^ (2 ^ N), Nat.pow_pos (by decide), fun u hu => ?_⟩
      have h1 : 2 ^ N ≤ Nat.log 2 u := by
        have := Nat.log_mono_right (b := 2) hu
        rwa [Nat.log_pow (by decide : 1 < 2)] at this
      have h2 := Nat.clog_mono_right 2 h1
      rwa [Nat.clog_pow 2 N (by decide : 1 < 2)] at h2
    exact hgen (2 ^ 32)
  obtain ⟨u₀, hu₀_pos, hu₀_clog⟩ := hu0_exists
  refine ⟨1 / (2 ^ 22 : ℝ), by positivity, 1 / (2 ^ 202 : ℝ), by positivity, u₀, ?_⟩
  intro u hu
  set L := Nat.log 2 u
  have hL_ge : 2 ^ 32 ≤ Nat.clog 2 L := hu₀_clog u hu
  have ⟨hL24, _, _, _, _, _, _, hK_sum, _⟩ := stage2_param_arith hL_ge
  set L₀ := L - (stage1K L + stage2K L + 6)
  have hL₀_ge : L / 2 ≤ L₀ := by dsimp [L₀]; omega
  have hL₀_le : L₀ ≤ L := Nat.sub_le _ _
  have hL₀_64 : 64 ≤ L₀ := by omega
  obtain ⟨H₀, hH₀_i, hH₀_prob⟩ := hStage0 L₀ hL₀_64
  obtain ⟨H₁, hH₁_i, hH₁_prob⟩ := stage1_graph_exists_of_stage0 hL24 hL₀_ge hL₀_le H₀ hH₀_i hH₀_prob
  obtain ⟨H₂, hH₂_i, hH₂_avoid⟩ := stage2_fixed_order_exists_of_stage1 hL_ge hL₀_ge hL₀_le H₁ hH₁_i hH₁_prob
  let U₂ := 4 * stage2T L * (4 * stage1T L * (3 * 2 ^ L₀))
  -- Exact dyadic alignment: `U₂ = 3 * 2^(L - 2)` so `3 * u / 8 < U₂ ≤ 3 * u / 4 ≤ u`!
  have hU₂_eq : U₂ = 3 * 2 ^ (L - 2) := by
    change 4 * 2 ^ stage2K L * (4 * 2 ^ stage1K L * (3 * 2 ^ L₀)) = 3 * 2 ^ (L - 2)
    rw [dyadic_align_nat, show 4 + (stage2K L + stage1K L + L₀) = L - 2 by dsimp [L₀]; omega]
  have hu_pos : 0 < u := lt_of_lt_of_le hu₀_pos hu
  have h2L_le : 2 ^ L ≤ u := Nat.pow_log_le_self 2 (Nat.ne_of_gt hu_pos)
  have hu_lt : u < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) u
  have hU₂_pos : 1 ≤ U₂ := by rw [hU₂_eq]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hU₂_le_u : U₂ ≤ u := by
    rw [hU₂_eq]
    have hsplit : 2 ^ L = 4 * 2 ^ (L - 2) := by
      have h4 : (4 : ℕ) = 2 ^ 2 := by decide
      rw [h4, ← pow_add, show 2 + (L - 2) = L by omega]
    omega
  have hu_lt_3U₂ : u < 3 * U₂ := by
    rw [hU₂_eq]
    have hsplit : 2 ^ (L + 1) = 8 * 2 ^ (L - 2) := by
      have h8 : (8 : ℕ) = 2 ^ 3 := by decide
      rw [h8, ← pow_add, show 3 + (L - 2) = L + 1 by omega]
    omega
  obtain ⟨H, hbl, hbr, hmin, htau⟩ := twin_pad_bipartite hU₂_pos hU₂_le_u H₂ hH₂_i hH₂_avoid
  refine ⟨H, hbl, hbr, ?_, ?_⟩
  · -- `1 / 2^22 * u ≤ U₂ / 2^20`
    intro k hk
    have h1 := hmin k hk
    have hbound : (1 / (2 ^ 22 : ℝ)) * (u : ℝ) ≤ ((U₂ / 2 ^ 20 : ℕ) : ℝ) := by
      have hU₂_big : 2 ^ 24 ≤ U₂ := by
        rw [hU₂_eq]
        have : 2 ^ 24 ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hnat : u ≤ 4 * (2 ^ 20 * (U₂ / 2 ^ 20)) := by omega
      have hR : (u : ℝ) ≤ 4 * ((2 ^ 20 : ℝ) * ((U₂ / 2 ^ 20 : ℕ) : ℝ)) := by exact_mod_cast hnat
      linarith
    exact le_trans hbound h1
  · -- `1 / 2^202 * u ≤ U₂ / 2^200`
    have hbound : (1 / (2 ^ 202 : ℝ)) * (u : ℝ) ≤ ((U₂ / 2 ^ 200 : ℕ) : ℝ) := by
      have hU₂_big : 2 ^ 204 ≤ U₂ := by
        rw [hU₂_eq]
        have hL_206 : 206 ≤ L := le_trans (by norm_num) hL24
        have : 2 ^ 204 ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hnat : u ≤ 4 * (2 ^ 200 * (U₂ / 2 ^ 200)) := by omega
      have hR : (u : ℝ) ≤ 4 * ((2 ^ 200 : ℝ) * ((U₂ / 2 ^ 200 : ℕ) : ℝ)) := by exact_mod_cast hnat
      linarith
    exact le_trans hbound htau

/-- **Unconditional Theorem 1 (`BipartiteThm1`)**:
End-to-end unconditional proof of Henriksson's bipartite Theorem 1 (Stages 0 → 1 → 2 + Twin Padding). -/
theorem bipartite_thm1 : BipartiteThm1 :=
  bipartite_thm1_of_stage0 stage0_base_graph_exists

/-- Direct Part I disproof from `BipartiteThm1`. -/
theorem erdos_611_parts_i_disproved_of_bipartite_thm1 (hThm1 : BipartiteThm1) :
    ¬ Erdos611PartIStmt := by
  obtain ⟨a, ha, b, hb, u₀, hfam⟩ := hThm1
  refine disproof_erdos_611_parts_i_of_unbounded_family (a := a / 2) (b := b / 2) (by linarith) (by linarith) ?_
  intro N₀
  let u := max u₀ N₀
  obtain ⟨H, _, _, hmin, htau⟩ := hfam u (le_max_left u₀ N₀)
  let e : Fin (u + u) ≃ Fin u ⊕ Fin u := finSumFinEquiv.symm
  let G : SimpleGraph (Fin (u + u)) := Hᶜ.comap e
  refine ⟨u + u, by dsimp [u]; omega, G, ?_, ?_⟩
  · -- `AllMaximalCliquesAtLeast G ((a / 2) * (u + u))`
    rintro k ⟨S, hSmax, rfl⟩
    have hS' : Maximal (fun t : Finset _ => Hᶜ.IsClique (t : Set _)) (S.map e.toEmbedding) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
        exact hSmax.1 hx' hy' (fun h => hxy (by rw [h]))
      · intro t ht hsub x hx
        have hte : G.IsClique ((t.map e.symm.toEmbedding : Finset _) : Set _) := by
          intro x' hx' y' hy' hxy
          obtain ⟨x'', hx'', rfl⟩ := Finset.mem_map.mp hx'
          obtain ⟨y'', hy'', rfl⟩ := Finset.mem_map.mp hy'
          change Hᶜ.Adj (e (e.symm x'')) (e (e.symm y''))
          rw [e.apply_symm_apply, e.apply_symm_apply]
          exact ht hx'' hy'' (fun h => hxy (by rw [h]))
        have hSsub : S ⊆ t.map e.symm.toEmbedding := fun y hy =>
          Finset.mem_map.mpr ⟨e y, hsub (Finset.mem_map.mpr ⟨y, hy, rfl⟩), e.symm_apply_apply y⟩
        exact Finset.mem_map.mpr ⟨e.symm x, hSmax.2 hte hSsub (Finset.mem_map.mpr ⟨x, hx, rfl⟩), e.apply_symm_apply x⟩
    have hmem : S.card ∈ Hᶜ.cliqueSizes := ⟨S.map e.toEmbedding, hS', Finset.card_map _⟩
    have h1 := hmin S.card hmem
    have h2 : (a / 2) * ((u + u : ℕ) : ℝ) = a * (u : ℝ) := by push_cast; ring
    linarith
  · -- `(b / 2) * (u + u) ≤ G.cliqueTransversalNumber`
    have htau_eq : Hᶜ.cliqueTransversalNumber ≤ G.cliqueTransversalNumber := by
      have hne : {k | ∃ T : Finset (Fin (u + u)), G.IsCliqueTransversal T ∧ T.card = k}.Nonempty := by
        refine ⟨u + u, Finset.univ, fun s hs => ?_, by simp⟩
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hs.2)
        exact ⟨v, hv, Finset.mem_univ v⟩
      apply le_csInf hne
      rintro k ⟨T, hT, rfl⟩
      refine Nat.sInf_le ⟨T.map e.toEmbedding, ?_, Finset.card_map _⟩
      intro s hs
      have hs' : G.IsBigMaximalClique (s.map e.symm.toEmbedding) := by
        refine ⟨⟨?_, ?_⟩, by rw [Finset.card_map]; exact hs.2⟩
        · intro x hx y hy hxy
          obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
          change Hᶜ.Adj (e (e.symm x')) (e (e.symm y'))
          rw [e.apply_symm_apply, e.apply_symm_apply]
          exact hs.1.1 hx' hy' (fun h => hxy (by rw [h]))
        · intro t ht hsub x hx
          have hte : Hᶜ.IsClique ((t.map e.toEmbedding : Finset _) : Set _) := by
            intro x' hx' y' hy' hxy
            obtain ⟨x'', hx'', rfl⟩ := Finset.mem_map.mp hx'
            obtain ⟨y'', hy'', rfl⟩ := Finset.mem_map.mp hy'
            exact ht hx'' hy'' (fun h => hxy (by rw [h]))
          have hssub : s ⊆ t.map e.toEmbedding := fun y hy =>
            Finset.mem_map.mpr ⟨e.symm y, hsub (Finset.mem_map.mpr ⟨y, hy, rfl⟩), e.apply_symm_apply y⟩
          exact Finset.mem_map.mpr ⟨e x, hs.1.2 hte hssub (Finset.mem_map.mpr ⟨x, hx, rfl⟩), e.symm_apply_apply x⟩
      obtain ⟨v, hvS, hvT⟩ := hT _ hs'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hvS
      exact ⟨w, hw, Finset.mem_map.mpr ⟨e.symm w, hvT, e.apply_symm_apply w⟩⟩
    have htauR : (Hᶜ.cliqueTransversalNumber : ℝ) ≤ (G.cliqueTransversalNumber : ℝ) := by
      exact_mod_cast htau_eq
    have h2 : (b / 2) * ((u + u : ℕ) : ℝ) = b * (u : ℝ) := by push_cast; ring
    linarith

/-- **Unconditional Part I Disproof (`¬ Erdos611PartIStmt`)** — exact `fc 611` Part I refutation. -/
theorem erdos_611_parts_i_disproved : ¬ Erdos611PartIStmt :=
  erdos_611_parts_i_disproved_of_bipartite_thm1 bipartite_thm1

end Erdos611Stage12Bridge

namespace Erdos611Part2

/-- `AllMaximalCliquesAtLeast G k` means that every maximal clique of `G` has at least `k`
vertices. -/
def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ s ∈ G.cliqueSizes, k ≤ (s : ℝ)

/-- `cliqueThreshold c n` is `k_c(n)`: the least `k` such that every graph on `n` vertices whose
maximal cliques all have at least `k` vertices satisfies `τ(G) < (1 - c)n`. -/
noncomputable def cliqueThreshold (c : ℝ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ G : SimpleGraph (Fin n), AllMaximalCliquesAtLeast G (k : ℝ) →
    (G.cliqueTransversalNumber : ℝ) < (1 - c) * (n : ℝ)}

/-! ### Section 0: Core Complement Duality, Padding, Blowup & Hypergraph Assembly -/

lemma cliqueTransversalNumber_le_of_transversal {V : Type} {G : SimpleGraph V}
    {T : Finset V} (hT : G.IsCliqueTransversal T) :
    G.cliqueTransversalNumber ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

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

lemma comap_maxIndep_image_max {V W : Type} [Fintype V] [DecidableEq W]
    {H : SimpleGraph W} {π : V → W} (hπ : Function.Surjective π)
    {S : Finset V} (hS : Maximal (fun t : Finset V => (H.comap π).IsIndepSet (t : Set V)) S) :
    Maximal (fun t : Finset W => H.IsIndepSet (t : Set W)) (S.image π) := by
  classical
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab hadj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact hS.1 hx hy (fun h => hab (congrArg π h)) hadj
  · intro t ht hsub w hw
    obtain ⟨v, rfl⟩ := hπ w
    by_contra hnot
    have hvS : v ∉ S := fun hv => hnot (Finset.mem_image_of_mem π hv)
    have hins : (H.comap π).IsIndepSet ((insert v S : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      have hno : ∀ u ∈ S, ¬ H.Adj (π v) (π u) := fun u hu hvu =>
        ht hw (hsub (Finset.mem_image_of_mem π hu)) (H.ne_of_adj hvu) hvu
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact hno y hy hadj
      · exact hno x hx hadj.symm
      · exact hS.1 hx hy hxy hadj
    exact hvS (hS.2 hins (Finset.subset_insert v S) (Finset.mem_insert_self v S))

lemma comap_preimage_maxIndep {V W : Type} [Fintype V] [DecidableEq W]
    {H : SimpleGraph W} {π : V → W} (hπ : Function.Surjective π)
    {S₀ : Finset W} (hS₀ : Maximal (fun t : Finset W => H.IsIndepSet (t : Set W)) S₀) :
    Maximal (fun t : Finset V => (H.comap π).IsIndepSet (t : Set V))
      (Finset.univ.filter (fun v => π v ∈ S₀)) := by
  classical
  let S : Finset V := Finset.univ.filter (fun v => π v ∈ S₀)
  refine ⟨?_, ?_⟩
  · intro x hx y hy _ hadj
    exact hS₀.1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (H.ne_of_adj hadj) hadj
  · intro t ht hSt v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    have hins : H.IsIndepSet ((insert (π v) S₀ : Finset W) : Set W) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      have hno : ∀ w ∈ S₀, ¬ H.Adj (π v) w := by
        intro w hw hvw
        obtain ⟨u, rfl⟩ := hπ w
        exact ht hv (hSt (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hw⟩))
          (fun h => H.ne_of_adj hvw (congrArg π h)) hvw
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab rfl
      · exact hno b hb hadj
      · exact hno a ha hadj.symm
      · exact hS₀.1 ha hb hab hadj
    exact hS₀.2 hins (Finset.subset_insert (π v) S₀) (Finset.mem_insert_self (π v) S₀)

lemma comap_allMaximalCliquesAtLeast {V W : Type} [Fintype V] [DecidableEq W]
    {H : SimpleGraph W} {π : V → W} (hπ : Function.Surjective π) {k : ℝ}
    (hH : AllMaximalCliquesAtLeast Hᶜ k) :
    AllMaximalCliquesAtLeast (H.comap π)ᶜ k := by
  intro s ⟨S, hSmax, hScard⟩
  rw [maximal_clique_compl_iff] at hSmax
  have hImg := comap_maxIndep_image_max hπ hSmax
  have hge : k ≤ ((S.image π).card : ℝ) :=
    hH (S.image π).card ⟨S.image π, (maximal_clique_compl_iff H _).mpr hImg, rfl⟩
  have hleR : ((S.image π).card : ℝ) ≤ (s : ℝ) := by
    rw [← hScard]; exact_mod_cast Finset.card_image_le
  exact le_trans hge hleR

lemma comap_compl_cliqueTransversalNumber_ge {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {π : V → W} (hπ : Function.Surjective π) :
    Hᶜ.cliqueTransversalNumber ≤ (H.comap π)ᶜ.cliqueTransversalNumber := by
  classical
  have hne : {k | ∃ T : Finset V, (H.comap π)ᶜ.IsCliqueTransversal T ∧ T.card = k}.Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, ?_, Finset.card_univ⟩
    intro s hs
    have hpos : 0 < s.card := by have := hs.2; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, hv, Finset.mem_univ v⟩
  apply le_csInf hne
  rintro k ⟨T, hT, rfl⟩
  have hTimg : Hᶜ.IsCliqueTransversal (T.image π) := by
    intro S₀ hS₀
    have hS₀I := (maximal_clique_compl_iff H S₀).mp hS₀.1
    let S : Finset V := Finset.univ.filter (fun v => π v ∈ S₀)
    have hSI := comap_preimage_maxIndep hπ hS₀I
    have hSge2 : 2 ≤ S.card := by
      have himg : S.image π = S₀ := by
        ext w
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hv, h⟩ => h ▸ hv, fun hw => let ⟨v, hv⟩ := hπ w; ⟨v, hv ▸ hw, hv⟩⟩
      have := hS₀.2
      have hle : S₀.card ≤ S.card := himg ▸ Finset.card_image_le
      omega
    obtain ⟨v, hvS, hvT⟩ := hT S ⟨(maximal_clique_compl_iff (H.comap π) S).mpr hSI, hSge2⟩
    exact ⟨π v, (Finset.mem_filter.mp hvS).2, Finset.mem_image_of_mem π hvT⟩
  exact le_trans (cliqueTransversalNumber_le_of_transversal hTimg) Finset.card_image_le

lemma cliqueThreshold_le_self {c : ℝ} (_hc1 : c < 1) {n : ℕ}
    (hn2 : 2 ≤ n) (hn_large : 1 < (1 - c) * (n : ℝ)) :
    cliqueThreshold c n ≤ n := by
  classical
  apply Nat.sInf_le
  intro G hall
  have htr : G.IsCliqueTransversal {⟨0, by omega⟩} := by
    intro s hs
    have hs_ge_nat : n ≤ s.card := by exact_mod_cast hall s.card ⟨s, hs.1, rfl⟩
    have hs_univ : s = Finset.univ :=
      Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ s) (by simpa using hs_ge_nat))
    exact ⟨⟨0, by omega⟩, by rw [hs_univ]; exact Finset.mem_univ _, Finset.mem_singleton_self _⟩
  have htau_real : (G.cliqueTransversalNumber : ℝ) ≤ 1 := by
    exact_mod_cast (by simpa using cliqueTransversalNumber_le_of_transversal htr :
      G.cliqueTransversalNumber ≤ 1)
  linarith

theorem erdos_611_parts_ii_of_linear_threshold
    (hThm2 : ∀ c : ℝ, 0 < c → c < 1 → ∃ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n),
        AllMaximalCliquesAtLeast G (η * (n : ℝ)) ∧
        (1 - c) * (n : ℝ) ≤ (G.cliqueTransversalNumber : ℝ)) :
    ∀ c : ℝ, 0 < c → c < 1 →
      (fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  intro c hc0 hc1
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - c))
    refine ⟨max 2 N, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left 2 N) hn
    have hnN : N ≤ n := le_trans (le_max_right 2 N) hn
    have h1c_pos : 0 < 1 - c := by linarith
    have hn_large : 1 < (1 - c) * (n : ℝ) := by
      have h1 : 1 / (1 - c) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
      linarith [(div_lt_iff₀ h1c_pos).mp h1]
    have hle : cliqueThreshold c n ≤ n := cliqueThreshold_le_self hc1 hn2 hn_large
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast hle
  · obtain ⟨η, hη, hev⟩ := hThm2 c hc0 hc1
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 / η, ?_⟩
    rw [Filter.eventually_atTop] at hev ⊢
    obtain ⟨N₁, hN₁⟩ := hev
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (1 - c))
    refine ⟨max 2 (max N₁ N₂), fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    obtain ⟨G, hGmin, hGtau⟩ := hN₁ n hnN₁
    have h1c_pos : 0 < 1 - c := by linarith
    have hn_large : 1 < (1 - c) * (n : ℝ) := by
      have h1 : 1 / (1 - c) < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hnN₂)
      linarith [(div_lt_iff₀ h1c_pos).mp h1]
    have hne : {k : ℕ | ∀ G : SimpleGraph (Fin n), AllMaximalCliquesAtLeast G (k : ℝ) →
        (G.cliqueTransversalNumber : ℝ) < (1 - c) * (n : ℝ)}.Nonempty := by
      refine ⟨n, ?_⟩
      intro G' hall'
      have htr : G'.IsCliqueTransversal {⟨0, by omega⟩} := by
        intro s hs
        have hs_ge_nat : n ≤ s.card := by exact_mod_cast hall' s.card ⟨s, hs.1, rfl⟩
        have hs_univ : s = Finset.univ :=
          Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ s) (by simpa using hs_ge_nat))
        exact ⟨⟨0, by omega⟩, by rw [hs_univ]; exact Finset.mem_univ _, Finset.mem_singleton_self _⟩
      have htau_real : (G'.cliqueTransversalNumber : ℝ) ≤ 1 := by
        exact_mod_cast (by simpa using cliqueTransversalNumber_le_of_transversal htr :
          G'.cliqueTransversalNumber ≤ 1)
      linarith
    have hη_le : η * (n : ℝ) ≤ (cliqueThreshold c n : ℝ) := by
      have hmem := Nat.sInf_mem hne
      by_contra hlt
      push Not at hlt
      have hallG : AllMaximalCliquesAtLeast G ((cliqueThreshold c n : ℕ) : ℝ) :=
        fun s hs => le_trans (le_of_lt hlt) (hGmin s hs)
      linarith [hmem G hallG]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul : (n : ℝ) ≤ (1 / η) * (cliqueThreshold c n : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη]
      linarith
    exact hmul

/-- The `D`-clique blowup of `H` on `V × Fin D`. -/
def cliqueBlowup {V : Type} (H : SimpleGraph V) (D : ℕ) : SimpleGraph (V × Fin D) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ H.Adj u.1 v.1
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, hne⟩ | h
    · exact hne rfl
    · exact H.loopless.irrefl u.1 h⟩

theorem cliqueBlowup_maxIndep_proj {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {D : ℕ} (hD : 1 ≤ D)
    {S : Finset (V × Fin D)}
    (hS : Maximal (fun t : Finset (V × Fin D) => (cliqueBlowup H D).IsIndepSet (t : Set _)) S) :
    Maximal (fun t : Finset V => H.IsIndepSet (t : Set V)) (S.image Prod.fst) ∧
      S.card = (S.image Prod.fst).card := by
  classical
  have hinj : Set.InjOn Prod.fst (S : Set (V × Fin D)) := by
    intro a ha b hb hab
    by_contra hne
    exact hS.1 ha hb hne (Or.inl ⟨hab, fun h => hne (Prod.ext hab h)⟩)
  refine ⟨⟨?_, ?_⟩, (Finset.card_image_of_injOn hinj).symm⟩
  · intro u hu v hv huv hadj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    exact hS.1 ha hb (fun h => huv (congrArg Prod.fst h)) (Or.inr hadj)
  · intro t ht hsub v hv
    by_contra hvnot
    let w : V × Fin D := (v, ⟨0, by omega⟩)
    have hwS : w ∉ S := fun h => hvnot (Finset.mem_image.mpr ⟨w, h, rfl⟩)
    have hins : (cliqueBlowup H D).IsIndepSet ((insert w S : Finset _) : Set _) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      have hno : ∀ x ∈ S, ¬ (cliqueBlowup H D).Adj w x := by
        intro x hx hwx
        rcases hwx with ⟨h1, _⟩ | h1
        · exact hvnot (Finset.mem_image.mpr ⟨x, hx, h1.symm⟩)
        · exact ht hv (hsub (Finset.mem_image_of_mem Prod.fst hx)) (H.ne_of_adj h1) h1
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab rfl
      · exact hno b hb hadj
      · exact hno a ha hadj.symm
      · exact hS.1 ha hb hab hadj
    exact hwS (hS.2 hins (Finset.subset_insert w S) (Finset.mem_insert_self w S))

theorem cliqueBlowup_lift_maxIndep {V : Type} [DecidableEq V]
    {H : SimpleGraph V} {D : ℕ} {S₀ : Finset V}
    (hS₀ : Maximal (fun t : Finset V => H.IsIndepSet (t : Set V)) S₀)
    (c : V → Fin D) :
    Maximal (fun t : Finset (V × Fin D) => (cliqueBlowup H D).IsIndepSet (t : Set _))
      (S₀.image (fun v => (v, c v))) := by
  classical
  let S : Finset (V × Fin D) := S₀.image (fun v => (v, c v))
  refine ⟨?_, ?_⟩
  · intro a ha b hb _ hadj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    rcases hadj with ⟨h1, h2⟩ | h1
    · dsimp only at h1 h2; subst h1; exact h2 rfl
    · exact hS₀.1 hu hv (H.ne_of_adj h1) h1
  · intro t ht hSt x hx
    by_contra hxS
    by_cases hx1 : x.1 ∈ S₀
    · have hmem : (x.1, c x.1) ∈ t := hSt (Finset.mem_image_of_mem _ hx1)
      have hx2 : x.2 ≠ c x.1 := fun hEq =>
        hxS (Finset.mem_image.mpr ⟨x.1, hx1, Prod.ext rfl hEq.symm⟩)
      exact ht hx hmem (fun h => hx2 (congrArg Prod.snd h)) (Or.inl ⟨rfl, hx2⟩)
    · have hne_indep : ¬ H.IsIndepSet ((insert x.1 S₀ : Finset V) : Set V) := fun hins =>
        hx1 (hS₀.2 hins (Finset.subset_insert x.1 S₀) (Finset.mem_insert_self x.1 S₀))
      have hex_nbr : ∃ u ∈ S₀, H.Adj x.1 u := by
        by_contra hall
        push Not at hall
        apply hne_indep
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact hab rfl
        · exact hall b hb hadj
        · exact hall a ha hadj.symm
        · exact hS₀.1 ha hb hab hadj
      obtain ⟨u, hu, hxu⟩ := hex_nbr
      exact ht hx (hSt (Finset.mem_image_of_mem _ hu))
        (fun h => H.ne_of_adj hxu (congrArg Prod.fst h)) (Or.inr hxu)

theorem cliqueBlowup_hitting_of_unmissed {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {D : ℕ} {W : Finset (V × Fin D)}
    (hmiss : (Finset.univ.filter (fun v : V => ∀ j : Fin D, (v, j) ∉ W)).card <
      Hᶜ.cliqueTransversalNumber) :
    ∃ S : Finset (V × Fin D), S ⊆ W ∧
      (cliqueBlowup H D)ᶜ.IsBigMaximalClique S := by
  classical
  let Missed : Finset V := Finset.univ.filter (fun v : V => ∀ j : Fin D, (v, j) ∉ W)
  have hnot_tr : ¬ Hᶜ.IsCliqueTransversal Missed := fun htr =>
    not_le_of_gt hmiss (cliqueTransversalNumber_le_of_transversal htr)
  unfold SimpleGraph.IsCliqueTransversal at hnot_tr
  push Not at hnot_tr
  obtain ⟨S₀, hS₀big, hS₀disj⟩ := hnot_tr
  have hS₀I := (maximal_clique_compl_iff H S₀).mp hS₀big.1
  have hex_j : ∀ v : V, v ∈ S₀ → ∃ j : Fin D, (v, j) ∈ W := by
    intro v hv
    by_contra hnone
    push Not at hnone
    exact hS₀disj v hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnone⟩)
  let c : V → Fin D := fun v =>
    if hv : v ∈ S₀ then Classical.choose (hex_j v hv)
    else Classical.choose (hex_j (Classical.choose (Finset.card_pos.mp (by have := hS₀big.2; omega)))
      (Classical.choose_spec (Finset.card_pos.mp (by have := hS₀big.2; omega))))
  let S : Finset (V × Fin D) := S₀.image (fun v => (v, c v))
  refine ⟨S, ?_, (maximal_clique_compl_iff (cliqueBlowup H D) S).mpr (cliqueBlowup_lift_maxIndep hS₀I c), ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    dsimp only [c]
    simp only [hv, ↓reduceDIte]
    exact Classical.choose_spec (hex_j v hv)
  · rw [Finset.card_image_of_injective S₀ (fun a b h => congrArg Prod.fst h)]
    exact hS₀big.2

/-- A linear, Berge-triangle-free hypergraph on `Fin N`. -/
structure LinearBergeFreeHypergraph (N : ℕ) where
  edges : Finset (Finset (Fin N))
  linear : ∀ E₁ ∈ edges, ∀ E₂ ∈ edges, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1
  no_berge_triangle : ∀ E₁ ∈ edges, ∀ E₂ ∈ edges, ∀ E₃ ∈ edges,
    E₁ ≠ E₂ → E₂ ≠ E₃ → E₁ ≠ E₃ →
    ∀ x y z : Fin N, x ≠ y → y ≠ z → x ≠ z →
    ¬ (x ∈ E₁ ∧ y ∈ E₁ ∧ y ∈ E₂ ∧ z ∈ E₂ ∧ z ∈ E₃ ∧ x ∈ E₃)

structure LocalFibreFamily {N : ℕ} (ℋ : LinearBergeFreeHypergraph N) (m : ℕ) where
  adj : (E : Finset (Fin N)) → Fin N × Fin m → Fin N × Fin m → Prop
  symm : ∀ E u v, adj E u v → adj E v u
  irrefl : ∀ E u, ¬ adj E u u
  fibre_indep : ∀ E p i j, ¬ adj E (p, i) (p, j)

lemma LinearBergeFreeHypergraph.edge_unique {N : ℕ} (ℋ : LinearBergeFreeHypergraph N)
    {E₁ E₂ : Finset (Fin N)} (hE₁ : E₁ ∈ ℋ.edges) (hE₂ : E₂ ∈ ℋ.edges)
    {p q : Fin N} (hpq : p ≠ q) (hp₁ : p ∈ E₁) (hq₁ : q ∈ E₁) (hp₂ : p ∈ E₂) (hq₂ : q ∈ E₂) :
    E₁ = E₂ := by
  by_contra hne
  have hle := ℋ.linear E₁ hE₁ E₂ hE₂ hne
  have hsub : ({p, q} : Finset (Fin N)) ⊆ E₁ ∩ E₂ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hp₁, hp₂⟩
    · exact Finset.mem_inter.mpr ⟨hq₁, hq₂⟩
  have h2 : 2 ≤ (E₁ ∩ E₂).card := (Finset.card_pair hpq) ▸ Finset.card_le_card hsub
  omega

def assembledGraph {N m : ℕ} (ℋ : LinearBergeFreeHypergraph N)
    (localG : LocalFibreFamily ℋ m) : SimpleGraph (Fin N × Fin m) where
  Adj u v :=
    u.1 ≠ v.1 ∧
    ((∃ E ∈ ℋ.edges, u.1 ∈ E ∧ v.1 ∈ E ∧ localG.adj E u v) ∨
     (∀ E ∈ ℋ.edges, ¬ (u.1 ∈ E ∧ v.1 ∈ E)))
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨E, hE, hu, hv, hadj⟩ | hnone
    · exact Or.inl ⟨E, hE, hv, hu, localG.symm E u v hadj⟩
    · exact Or.inr (fun E hE ⟨hv, hu⟩ => hnone E hE ⟨hu, hv⟩)⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

def localEdgeGraph {N m : ℕ} {ℋ : LinearBergeFreeHypergraph N}
    (localG : LocalFibreFamily ℋ m) (E : Finset (Fin N)) : SimpleGraph (Fin N × Fin m) where
  Adj u v := u.1 ∈ E ∧ v.1 ∈ E ∧ localG.adj E u v
  symm := ⟨fun u v ⟨hu, hv, h⟩ => ⟨hv, hu, localG.symm E u v h⟩⟩
  loopless := ⟨fun u ⟨_, _, h⟩ => localG.irrefl E u h⟩

lemma assembledGraph_adj_iff_local {N m : ℕ} {ℋ : LinearBergeFreeHypergraph N}
    {localG : LocalFibreFamily ℋ m} {E : Finset (Fin N)} (hE : E ∈ ℋ.edges)
    {u v : Fin N × Fin m} (hu : u.1 ∈ E) (hv : v.1 ∈ E) :
    (assembledGraph ℋ localG).Adj u v ↔ localG.adj E u v := by
  constructor
  · rintro ⟨hne, ⟨E', hE', hu', hv', hadj⟩ | hnone⟩
    · exact (ℋ.edge_unique hE' hE hne hu' hv' hu hv) ▸ hadj
    · exact (hnone E hE ⟨hu, hv⟩).elim
  · intro hadj
    have hne : u.1 ≠ v.1 := by
      intro heq
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; dsimp at heq; subst heq
      exact localG.fibre_indep E u1 u2 v2 hadj
    exact ⟨hne, Or.inl ⟨E, hE, hu, hv, hadj⟩⟩

lemma assembledGraph_indep_two_fibres_unique_edge {N m : ℕ} {ℋ : LinearBergeFreeHypergraph N}
    {localG : LocalFibreFamily ℋ m} {S : Finset (Fin N × Fin m)}
    (hS : (assembledGraph ℋ localG).IsIndepSet (S : Set _))
    {u v : Fin N × Fin m} (hu : u ∈ S) (hv : v ∈ S) (huv : u.1 ≠ v.1) :
    ∃! E ∈ ℋ.edges, ∀ w ∈ S, w.1 ∈ E := by
  have hnotadj : ¬ (assembledGraph ℋ localG).Adj u v :=
    hS hu hv (fun h => huv (congrArg Prod.fst h))
  have hexE : ∃ E ∈ ℋ.edges, u.1 ∈ E ∧ v.1 ∈ E := by
    by_contra hnone; push Not at hnone
    exact hnotadj ⟨huv, Or.inr (fun E hE ⟨h1, h2⟩ => hnone E hE h1 h2)⟩
  obtain ⟨E, hE, huE, hvE⟩ := hexE
  refine ⟨E, ⟨hE, ?_⟩, fun E' ⟨hE', hsub⟩ =>
    ℋ.edge_unique hE' hE huv (hsub u hu) (hsub v hv) huE hvE⟩
  intro w hw
  by_cases hwu : w.1 = u.1
  · exact hwu ▸ huE
  by_cases hwv : w.1 = v.1
  · exact hwv ▸ hvE
  have hnot_wu : ¬ (assembledGraph ℋ localG).Adj w u :=
    hS hw hu (fun h => hwu (congrArg Prod.fst h))
  have hnot_wv : ¬ (assembledGraph ℋ localG).Adj w v :=
    hS hw hv (fun h => hwv (congrArg Prod.fst h))
  have hex1 : ∃ E1 ∈ ℋ.edges, w.1 ∈ E1 ∧ u.1 ∈ E1 := by
    by_contra hnone; push Not at hnone
    exact hnot_wu ⟨hwu, Or.inr (fun E1 hE1 ⟨h1, h2⟩ => hnone E1 hE1 h1 h2)⟩
  have hex2 : ∃ E2 ∈ ℋ.edges, w.1 ∈ E2 ∧ v.1 ∈ E2 := by
    by_contra hnone; push Not at hnone
    exact hnot_wv ⟨hwv, Or.inr (fun E2 hE2 ⟨h1, h2⟩ => hnone E2 hE2 h1 h2)⟩
  obtain ⟨E1, hE1, hwE1, huE1⟩ := hex1
  obtain ⟨E2, hE2, hwE2, hvE2⟩ := hex2
  by_contra hwNotE
  have hE1_ne : E1 ≠ E := fun h => hwNotE (h ▸ hwE1)
  have hE2_ne : E2 ≠ E := fun h => hwNotE (h ▸ hwE2)
  have hE1_ne_E2 : E1 ≠ E2 := fun hEq =>
    hE2_ne (ℋ.edge_unique hE2 hE huv (hEq ▸ huE1) hvE2 huE hvE)
  exact ℋ.no_berge_triangle E hE E2 hE2 E1 hE1 hE2_ne.symm hE1_ne_E2.symm hE1_ne.symm
    u.1 v.1 w.1 huv (Ne.symm hwv) (Ne.symm hwu) ⟨huE, hvE, hvE2, hwE2, hwE1, huE1⟩

lemma assembledGraph_maxIndep_card_ge {N m lam : ℕ} (hN : 0 < N) (hlam_le : lam ≤ m)
    (ℋ : LinearBergeFreeHypergraph N) (localG : LocalFibreFamily ℋ m)
    (hlocal_min : ∀ E ∈ ℋ.edges, ∀ S : Finset (Fin N × Fin m),
      (∀ w ∈ S, w.1 ∈ E) →
      Maximal (fun t : Finset (Fin N × Fin m) =>
        (∀ w ∈ t, w.1 ∈ E) ∧ (localEdgeGraph localG E).IsIndepSet (t : Set _)) S →
      lam ≤ S.card)
    {S : Finset (Fin N × Fin m)}
    (hS : Maximal (fun t : Finset (Fin N × Fin m) => (assembledGraph ℋ localG).IsIndepSet (t : Set _)) S) :
    lam ≤ S.card := by
  classical
  by_cases htwo : ∃ u ∈ S, ∃ v ∈ S, u.1 ≠ v.1
  · obtain ⟨u, hu, v, hv, huv⟩ := htwo
    obtain ⟨E, ⟨hE, hSE⟩, -⟩ := assembledGraph_indep_two_fibres_unique_edge hS.1 hu hv huv
    apply hlocal_min E hE S hSE
    refine ⟨⟨hSE, ?_⟩, ?_⟩
    · intro a ha b hb hab hadj
      exact hS.1 ha hb hab ((assembledGraph_adj_iff_local hE (hSE a ha) (hSE b hb)).mpr hadj.2.2)
    · intro t ⟨htE, htIndep⟩ hSt
      refine hS.2 (fun a ha b hb hab hadj =>
        htIndep ha hb hab ⟨htE a ha, htE b hb, (assembledGraph_adj_iff_local hE (htE a ha) (htE b hb)).mp hadj⟩) hSt
  · push Not at htwo
    by_cases hSe : S.Nonempty
    · obtain ⟨u0, hu0⟩ := hSe
      let F0 : Finset (Fin N × Fin m) := Finset.univ.filter (fun w => w.1 = u0.1)
      have hF0sub : F0 ⊆ S := by
        intro w hw
        have hw1 : w.1 = u0.1 := (Finset.mem_filter.mp hw).2
        by_contra hwS
        have hins : (assembledGraph ℋ localG).IsIndepSet ((insert w S : Finset _) : Set _) := by
          intro a ha b hb hab hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact hab rfl
          · exact hadj.1 (hw1.trans (htwo u0 hu0 b hb))
          · exact hadj.1 ((htwo u0 hu0 a ha).symm.trans hw1.symm)
          · exact hS.1 ha hb hab hadj
        exact hwS (hS.2 hins (Finset.subset_insert w S) (Finset.mem_insert_self w S))
      have hF0card : F0.card = m := by
        have hbij : F0 = (Finset.univ : Finset (Fin m)).image (fun i => (u0.1, i)) := by
          ext ⟨p, i⟩; simp [F0, eq_comm]
        rw [hbij, Finset.card_image_of_injective _ (fun i j h => congrArg Prod.snd h),
            Finset.card_univ, Fintype.card_fin]
      have hle := Finset.card_le_card hF0sub
      omega
    · by_cases hm0 : m = 0
      · omega
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSe
        subst hS0
        let v0 : Fin N × Fin m := (⟨0, hN⟩, ⟨0, by omega⟩)
        have h1 : (assembledGraph ℋ localG).IsIndepSet (({v0} : Finset _) : Set _) := by simp
        have := hS.2 h1 (Finset.empty_subset _) (Finset.mem_singleton_self v0)
        simp at this

lemma assembledGraph_local_maxIndep_is_global {N m : ℕ} {ℋ : LinearBergeFreeHypergraph N}
    {localG : LocalFibreFamily ℋ m} {E : Finset (Fin N)} (hE : E ∈ ℋ.edges)
    {S : Finset (Fin N × Fin m)}
    (hSE : ∀ w ∈ S, w.1 ∈ E)
    (hSloc : Maximal (fun t : Finset (Fin N × Fin m) =>
      (∀ w ∈ t, w.1 ∈ E) ∧ (localEdgeGraph localG E).IsIndepSet (t : Set _)) S)
    (htwo : ∃ u ∈ S, ∃ v ∈ S, u.1 ≠ v.1) :
    Maximal (fun t : Finset (Fin N × Fin m) => (assembledGraph ℋ localG).IsIndepSet (t : Set _)) S := by
  obtain ⟨u, hu, v, hv, huv⟩ := htwo
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab hadj
    exact hSloc.1.2 ha hb hab ⟨hSE a ha, hSE b hb, (assembledGraph_adj_iff_local hE (hSE a ha) (hSE b hb)).mp hadj⟩
  · intro t ht hSt
    obtain ⟨E', ⟨hE', htE'⟩, _⟩ :=
      assembledGraph_indep_two_fibres_unique_edge ht (hSt hu) (hSt hv) huv
    have hEq : E' = E := ℋ.edge_unique hE' hE huv (htE' u (hSt hu)) (htE' v (hSt hv)) (hSE u hu) (hSE v hv)
    subst hEq
    exact hSloc.2 ⟨htE', fun a ha b hb hab hadj =>
      ht ha hb hab ((assembledGraph_adj_iff_local hE (htE' a ha) (htE' b hb)).mpr hadj.2.2)⟩ hSt

lemma amplification_transversal_ge_of_hitting {N m k : ℕ}
    (ℋ : LinearBergeFreeHypergraph N) (localG : LocalFibreFamily ℋ m)
    (hhit : ∀ W : Finset (Fin N × Fin m), k ≤ W.card →
      ∃ E ∈ ℋ.edges, ∃ S : Finset (Fin N × Fin m),
        S ⊆ W ∧ (∀ w ∈ S, w.1 ∈ E) ∧
        Maximal (fun t : Finset (Fin N × Fin m) =>
          (∀ w ∈ t, w.1 ∈ E) ∧ (localEdgeGraph localG E).IsIndepSet (t : Set _)) S ∧
        (∃ u ∈ S, ∃ v ∈ S, u.1 ≠ v.1)) :
    N * m + 1 - k ≤ (assembledGraph ℋ localG)ᶜ.cliqueTransversalNumber := by
  classical
  apply cliqueTransversalNumber_ge_of_avoid
  intro T hT
  let W : Finset (Fin N × Fin m) := Finset.univ \ T
  have hWcard : k ≤ W.card := by
    have hcard : W.card = N * m - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨E, hE, S, hSW, hSE, hSloc, u, hu, v, hv, huv⟩ := hhit W hWcard
  have hSglob := assembledGraph_local_maxIndep_is_global hE hSE hSloc ⟨u, hu, v, hv, huv⟩
  have hSmaxC := (maximal_clique_compl_iff (assembledGraph ℋ localG) S).mpr hSglob
  have hSge2 : 2 ≤ S.card := by
    have hne : u ≠ v := fun h => huv (congrArg Prod.fst h)
    have hsub : ({u, v} : Finset _) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
  exact ⟨S, ⟨hSmaxC, hSge2⟩, fun x hx hxT => (Finset.mem_sdiff.mp (hSW hx)).2 hxT⟩

/-! ### Section 1: Elementary Finite-Counting & Concentration Toolkit -/

/-- Finite averaging: if `∑ ω ∈ Ω, f ω < Ω.card * c`, then some `ω ∈ Ω` satisfies `f ω < c`. -/
lemma exists_lt_of_sum_lt {α : Type*} {Ω : Finset α}
    {f : α → ℝ} {c : ℝ} (hsum : ∑ ω ∈ Ω, f ω < (Ω.card : ℝ) * c) :
    ∃ ω ∈ Ω, f ω < c := by
  by_contra hall
  push Not at hall
  have hge : (Ω.card : ℝ) * c ≤ ∑ ω ∈ Ω, f ω := by
    calc (Ω.card : ℝ) * c = ∑ _ω ∈ Ω, c := by simp
      _ ≤ ∑ ω ∈ Ω, f ω := Finset.sum_le_sum hall
  linarith

/-- Finite Markov inequality on a `Finset`. -/
lemma card_filter_mul_le_sum {α : Type*} [DecidableEq α] (Ω : Finset α)
    (f : α → ℝ) (hf : ∀ ω ∈ Ω, 0 ≤ f ω) (t : ℝ) :
    ((Ω.filter (fun ω => t ≤ f ω)).card : ℝ) * t ≤ ∑ ω ∈ Ω, f ω := by
  classical
  calc ((Ω.filter (fun ω => t ≤ f ω)).card : ℝ) * t
      = ∑ _ω ∈ Ω.filter (fun ω => t ≤ f ω), t := by simp
    _ ≤ ∑ ω ∈ Ω.filter (fun ω => t ≤ f ω), f ω :=
        Finset.sum_le_sum (fun ω hω => (Finset.mem_filter.mp hω).2)
    _ ≤ ∑ ω ∈ Ω, f ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Ω) (fun ω hω _ => hf ω hω)

/-- Elementary Hoeffding scalar inequality: for all `μ ∈ [0, 1]` and `t : ℝ`,
`((1 - μ) + μ * exp t) * exp (-t * μ) ≤ exp (t ^ 2 / 8)`. -/
lemma hoeffding_scalar_bound {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (t : ℝ) :
    ((1 - μ) + μ * Real.exp t) * Real.exp (-t * μ) ≤ Real.exp (t ^ 2 / 8) := by
  by_cases h0 : μ = 0
  · subst h0; simp; positivity
  by_cases h1 : μ = 1
  · subst h1
    have hmul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [sub_self, zero_add, one_mul, mul_one, hmul]
    exact Real.one_le_exp (by positivity)
  have hμ0' : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm h0)
  have hμ1' : 0 < 1 - μ := by linarith [lt_of_le_of_ne hμ1 h1]
  have hpos : ∀ x : ℝ, 0 < (1 - μ) + μ * Real.exp x := fun x =>
    add_pos hμ1' (mul_pos hμ0' (Real.exp_pos x))
  let φ : ℝ → ℝ := fun x => Real.log ((1 - μ) + μ * Real.exp x) - x * μ - x ^ 2 / 8
  let ψ : ℝ → ℝ := fun x => (μ * Real.exp x) / ((1 - μ) + μ * Real.exp x) - μ - x / 4
  have hderiv_φ : ∀ x : ℝ, HasDerivAt φ (ψ x) x := by
    intro x
    have h1 : HasDerivAt (fun y => (1 - μ) + μ * Real.exp y) (μ * Real.exp x) x := by
      simpa [zero_add] using ((Real.hasDerivAt_exp x).const_mul μ).const_add (1 - μ)
    have h2 : HasDerivAt (fun y => Real.log ((1 - μ) + μ * Real.exp y))
        ((μ * Real.exp x) / ((1 - μ) + μ * Real.exp x)) x :=
      h1.log (ne_of_gt (hpos x))
    have h3 : HasDerivAt (fun y => y * μ) μ x := by
      simpa using (hasDerivAt_id x).mul_const μ
    have h4 : HasDerivAt (fun y => y ^ 2 / 8) (x / 4) x := by
      have := ((hasDerivAt_pow 2 x).div_const 8)
      convert this using 1; ring
    exact (h2.sub h3).sub h4
  have hderiv_ψ : ∀ x : ℝ, HasDerivAt ψ
      (((1 - μ) * (μ * Real.exp x)) / ((1 - μ) + μ * Real.exp x) ^ 2 - 1 / 4) x := by
    intro x
    have hn : HasDerivAt (fun y => μ * Real.exp y) (μ * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul μ
    have hd : HasDerivAt (fun y => (1 - μ) + μ * Real.exp y) (μ * Real.exp x) x := by
      simpa using hn.const_add (1 - μ)
    have hq := hn.div hd (ne_of_gt (hpos x))
    have hq' : HasDerivAt (fun y => (μ * Real.exp y) / ((1 - μ) + μ * Real.exp y))
        (((1 - μ) * (μ * Real.exp x)) / ((1 - μ) + μ * Real.exp x) ^ 2) x := by
      convert hq using 1; ring
    have hc : HasDerivAt (fun _ : ℝ => μ) 0 x := hasDerivAt_const x μ
    have hl : HasDerivAt (fun y : ℝ => y / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    convert (hq'.sub hc).sub hl using 1; ring
  have hψ_anti : Antitone ψ := by
    apply antitone_of_deriv_nonpos (fun x => (hderiv_ψ x).differentiableAt)
    intro x
    rw [(hderiv_ψ x).deriv]
    have hden : 0 < ((1 - μ) + μ * Real.exp x) ^ 2 := sq_pos_of_pos (hpos x)
    rw [sub_nonpos, div_le_iff₀ hden]
    nlinarith [sq_nonneg ((1 - μ) - μ * Real.exp x)]
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_diff : Differentiable ℝ φ := fun x => (hderiv_φ x).differentiableAt
  have hφ_le : φ t ≤ 0 := by
    rcases le_or_gt 0 t with ht | ht
    · have hanti : AntitoneOn φ (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact hφ_diff.continuous.continuousOn
        · exact fun x _ => (hderiv_φ x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hderiv_φ x).deriv]
          exact hψ0 ▸ hψ_anti (le_of_lt (by simpa using hx : 0 < x))
      exact hφ0 ▸ hanti (Set.mem_Ici.mpr le_rfl) ht ht
    · have hmono : MonotoneOn φ (Set.Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
        · exact hφ_diff.continuous.continuousOn
        · exact fun x _ => (hderiv_φ x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hderiv_φ x).deriv]
          exact hψ0 ▸ hψ_anti (le_of_lt (by simpa using hx : x < 0))
      exact hφ0 ▸ hmono (le_of_lt ht) (Set.mem_Iic.mpr le_rfl) (le_of_lt ht)
  have hlog : Real.log ((1 - μ) + μ * Real.exp t) ≤ t * μ + t ^ 2 / 8 := by
    dsimp only [φ] at hφ_le; linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (hpos t), Real.exp_add] at hexp
  calc ((1 - μ) + μ * Real.exp t) * Real.exp (-t * μ)
      ≤ (Real.exp (t * μ) * Real.exp (t ^ 2 / 8)) * Real.exp (-t * μ) :=
        mul_le_mul_of_nonneg_right hexp (le_of_lt (Real.exp_pos _))
    _ = Real.exp (t ^ 2 / 8) * (Real.exp (t * μ) * Real.exp (-(t * μ))) := by ring_nf
    _ = Real.exp (t ^ 2 / 8) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Finite Hoeffding MGF bound for a `[0, 1]`-valued vector `x : Fin g → ℝ`. -/
lemma hoeffding_mgf_bound {g : ℕ} (hg : 0 < g) (x : Fin g → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (t : ℝ) :
    let μ := (∑ j : Fin g, x j) / (g : ℝ)
    (∑ j : Fin g, Real.exp (t * (x j - μ))) ≤ (g : ℝ) * Real.exp (t ^ 2 / 8) := by
  intro μ
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hμ0 : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun j _ => (hx j).1) (le_of_lt hgR)
  have hμ1 : μ ≤ 1 := by
    rw [div_le_one hgR]
    calc ∑ j : Fin g, x j ≤ ∑ _j : Fin g, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hx j).2
      _ = (g : ℝ) := by simp
  have hconv : ∀ j : Fin g, Real.exp (t * x j) ≤ (1 - x j) + x j * Real.exp t := by
    intro j
    have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (by linarith [(hx j).2] : 0 ≤ 1 - x j) (hx j).1 (by ring : (1 - x j) + x j = 1)
    simpa [smul_eq_mul, mul_comm] using h1
  have hsum_exp : ∑ j : Fin g, Real.exp (t * x j) ≤ (g : ℝ) * ((1 - μ) + μ * Real.exp t) := by
    calc ∑ j : Fin g, Real.exp (t * x j)
        ≤ ∑ j : Fin g, ((1 - x j) + x j * Real.exp t) := Finset.sum_le_sum fun j _ => hconv j
      _ = (g : ℝ) - (∑ j : Fin g, x j) + (∑ j : Fin g, x j) * Real.exp t := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (g : ℝ) * ((1 - μ) + μ * Real.exp t) := by
          have hμg : (g : ℝ) * μ = ∑ j : Fin g, x j := mul_div_cancel₀ _ (ne_of_gt hgR)
          rw [← hμg]; ring
  have hfactor : ∑ j : Fin g, Real.exp (t * (x j - μ)) =
      (∑ j : Fin g, Real.exp (t * x j)) * Real.exp (-t * μ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hfactor]
  calc (∑ j : Fin g, Real.exp (t * x j)) * Real.exp (-t * μ)
      ≤ ((g : ℝ) * ((1 - μ) + μ * Real.exp t)) * Real.exp (-t * μ) :=
        mul_le_mul_of_nonneg_right hsum_exp (le_of_lt (Real.exp_pos _))
    _ = (g : ℝ) * (((1 - μ) + μ * Real.exp t) * Real.exp (-t * μ)) := by ring
    _ ≤ (g : ℝ) * Real.exp (t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (hoeffding_scalar_bound hμ0 hμ1 t) (le_of_lt hgR)

/-- Finite Hoeffding lower-tail bound on `Fin s → Fin g`: for any `[0, 1]`-valued `x : Fin g → ℝ`
with mean `μ` and any `δ ≥ 0`, the number of `s`-tuples `f : Fin s → Fin g` whose average is
at most `μ - δ` is at most `g^s * exp(-2 s δ^2)`. -/
lemma hoeffding_lower_tail {g s : ℕ} (hg : 0 < g) (hs : 0 < s) (x : Fin g → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    let μ := (∑ j : Fin g, x j) / (g : ℝ)
    ((Finset.univ.filter (fun f : Fin s → Fin g =>
        (∑ i : Fin s, x (f i)) / (s : ℝ) ≤ μ - δ)).card : ℝ) ≤
      (g : ℝ) ^ s * Real.exp (-2 * (s : ℝ) * δ ^ 2) := by
  classical
  intro μ
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  let t : ℝ := -4 * δ
  let Good : Finset (Fin s → Fin g) :=
    Finset.univ.filter (fun f => (∑ i : Fin s, x (f i)) / (s : ℝ) ≤ μ - δ)
  have h1 : (Good.card : ℝ) * Real.exp (4 * (s : ℝ) * δ ^ 2) ≤
      ∑ f : Fin s → Fin g, ∏ i : Fin s, Real.exp (t * (x (f i) - μ)) := by
    calc (Good.card : ℝ) * Real.exp (4 * (s : ℝ) * δ ^ 2)
        = ∑ _f ∈ Good, Real.exp (4 * (s : ℝ) * δ ^ 2) := by simp
      _ ≤ ∑ f ∈ Good, ∏ i : Fin s, Real.exp (t * (x (f i) - μ)) := by
          apply Finset.sum_le_sum
          intro f hf
          have havg : (∑ i : Fin s, x (f i)) / (s : ℝ) ≤ μ - δ := (Finset.mem_filter.mp hf).2
          have hsum_le : ∑ i : Fin s, (x (f i) - μ) ≤ -((s : ℝ) * δ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have := (div_le_iff₀ hsR).mp havg
            linarith
          rw [← Real.exp_sum]
          apply Real.exp_le_exp.mpr
          rw [← Finset.mul_sum]
          dsimp only [t]
          nlinarith
      _ ≤ ∑ f : Fin s → Fin g, ∏ i : Fin s, Real.exp (t * (x (f i) - μ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  have hprod : ∑ f : Fin s → Fin g, ∏ i : Fin s, Real.exp (t * (x (f i) - μ)) =
      (∑ j : Fin g, Real.exp (t * (x j - μ))) ^ s := by
    rw [← Fintype.prod_sum (fun (_ : Fin s) (j : Fin g) => Real.exp (t * (x j - μ)))]
    simp
  have hmgf : (∑ j : Fin g, Real.exp (t * (x j - μ))) ^ s ≤
      ((g : ℝ) * Real.exp (t ^ 2 / 8)) ^ s :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
      (hoeffding_mgf_bound hg x hx t) s
  have hcomb : (Good.card : ℝ) * Real.exp (4 * (s : ℝ) * δ ^ 2) ≤
      (g : ℝ) ^ s * Real.exp (2 * (s : ℝ) * δ ^ 2) := by
    calc (Good.card : ℝ) * Real.exp (4 * (s : ℝ) * δ ^ 2)
        ≤ ((g : ℝ) * Real.exp (t ^ 2 / 8)) ^ s := h1.trans (hprod ▸ hmgf)
      _ = (g : ℝ) ^ s * (Real.exp (t ^ 2 / 8)) ^ s := mul_pow _ _ _
      _ = (g : ℝ) ^ s * Real.exp ((s : ℝ) * (t ^ 2 / 8)) := by rw [← Real.exp_nat_mul]
      _ = (g : ℝ) ^ s * Real.exp (2 * (s : ℝ) * δ ^ 2) := by congr 2; dsimp only [t]; ring
  have hpos : 0 < Real.exp (4 * (s : ℝ) * δ ^ 2) := Real.exp_pos _
  rw [← le_div_iff₀ hpos] at hcomb
  calc (Good.card : ℝ)
      ≤ (g : ℝ) ^ s * Real.exp (2 * (s : ℝ) * δ ^ 2) / Real.exp (4 * (s : ℝ) * δ ^ 2) := hcomb
    _ = (g : ℝ) ^ s * Real.exp (2 * (s : ℝ) * δ ^ 2 - 4 * (s : ℝ) * δ ^ 2) := by
        rw [mul_div_assoc, ← Real.exp_sub]
    _ = (g : ℝ) ^ s * Real.exp (-2 * (s : ℝ) * δ ^ 2) := by congr 2; ring

/-- Exact count of bijections `e : α ≃ β` sending every element of `A` into `S`:
`S.card.descFactorial A.card * (Fintype.card α - A.card)!`. -/
lemma card_equiv_maps_into_aux (k : ℕ) :
    ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (_hcard : Fintype.card α = Fintype.card β) (A : Finset α) (S : Finset β),
      A.card = k →
      Fintype.card {e : α ≃ β // ∀ a ∈ A, e a ∈ S} =
        S.card.descFactorial k * Nat.factorial (Fintype.card α - k) := by
  induction k with
  | zero =>
    intro α β _ _ _ _ hcard A S hAk
    have hAe : A = ∅ := Finset.card_eq_zero.mp hAk
    subst hAe
    simp only [Nat.descFactorial_zero, Nat.sub_zero, one_mul]
    have hEquiv : {e : α ≃ β // ∀ a ∈ (∅ : Finset α), e a ∈ S} ≃ (α ≃ β) :=
      { toFun := Subtype.val
        invFun := fun e => ⟨e, fun _ h => (Finset.notMem_empty _ h).elim⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr hEquiv, Fintype.card_equiv (Fintype.equivOfCardEq hcard)]
  | succ k ih =>
    intro α β _ _ _ _ hcard A S hAk
    classical
    obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    let A' : Finset α := A.erase a₀
    have ha₀ : a₀ ∉ A' := Finset.notMem_erase a₀ A
    have hAins : insert a₀ A' = A := Finset.insert_erase ha₀A
    have hA'k : A'.card = k := by rw [Finset.card_erase_of_mem ha₀A, hAk]; omega
    let F : Finset (α ≃ β) := Finset.univ.filter (fun e => ∀ a ∈ A, e a ∈ S)
    have hF_card : Fintype.card {e : α ≃ β // ∀ a ∈ A, e a ∈ S} = F.card := Fintype.card_subtype _
    rw [hF_card]
    let Fy (y : β) : Finset (α ≃ β) := F.filter (fun e => e a₀ = y)
    have hpart : F = S.biUnion Fy := by
      ext e
      simp only [Finset.mem_biUnion, Fy, Finset.mem_filter]
      constructor
      · intro he
        have heS : e a₀ ∈ S := (Finset.mem_filter.mp he).2 a₀ ha₀A
        exact ⟨e a₀, heS, he, rfl⟩
      · rintro ⟨_, _, he, _⟩; exact he
    have hdisj : Set.PairwiseDisjoint (S : Set β) Fy := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
    rw [hpart, Finset.card_biUnion hdisj]
    have hfiber : ∀ y ∈ S, (Fy y).card =
        (S.card - 1).descFactorial k * Nat.factorial (Fintype.card α - 1 - k) := by
      intro y hy
      let A'' : Finset {x : α // x ≠ a₀} := Finset.univ.filter (fun x => x.1 ∈ A')
      let S'' : Finset {z : β // z ≠ y} := Finset.univ.filter (fun z => z.1 ∈ S.erase y)
      have hEquiv : {e : α ≃ β // e ∈ Fy y} ≃
          {e' : {x : α // x ≠ a₀} ≃ {z : β // z ≠ y} // ∀ x ∈ A'', e' x ∈ S''} := {
        toFun := fun ⟨e, he⟩ =>
          have heF : ∀ a ∈ A, e a ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          have hea₀ : e a₀ = y := (Finset.mem_filter.mp he).2
          let e' : {x : α // x ≠ a₀} ≃ {z : β // z ≠ y} := {
            toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective (h.trans hea₀.symm))⟩
            invFun := fun z => ⟨e.symm z.1, fun h => z.2 ((e.symm_apply_eq.mp h).trans hea₀)⟩
            left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
            right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
          }
          ⟨e', fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
            ⟨fun h => x.2 (e.injective (h.trans hea₀.symm)),
             heF x.1 (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).2)⟩⟩⟩
        invFun := fun ⟨e', he'⟩ =>
          let e : α ≃ β := {
            toFun := fun x => if hx : x = a₀ then y else (e' ⟨x, hx⟩).1
            invFun := fun z => if hz : z = y then a₀ else (e'.symm ⟨z, hz⟩).1
            left_inv := fun x => by
              by_cases hx : x = a₀
              · subst hx; simp
              · simp only [hx, ↓reduceDIte]
                have hne : (e' ⟨x, hx⟩).1 ≠ y := (e' ⟨x, hx⟩).2
                simp only [hne, ↓reduceDIte]
                exact congrArg Subtype.val (e'.symm_apply_apply ⟨x, hx⟩)
            right_inv := fun z => by
              by_cases hz : z = y
              · subst hz; simp
              · simp only [hz, ↓reduceDIte]
                have hne : (e'.symm ⟨z, hz⟩).1 ≠ a₀ := (e'.symm ⟨z, hz⟩).2
                simp only [hne, ↓reduceDIte]
                exact congrArg Subtype.val (e'.apply_symm_apply ⟨z, hz⟩)
          }
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => by
            rw [← hAins] at ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · simp [e, hy]
            · have hne : a ≠ a₀ := fun h => ha₀ (h ▸ ha')
              change (if hx : a = a₀ then y else (e' ⟨a, hx⟩).1) ∈ S
              simp only [hne, ↓reduceDIte]
              have hmem := (Finset.mem_filter.mp (he' ⟨a, hne⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩))).2
              exact Finset.mem_of_mem_erase hmem⟩, by simp [e]⟩⟩
        left_inv := fun ⟨e, he⟩ => by
          have hea₀ : e a₀ = y := (Finset.mem_filter.mp he).2
          apply Subtype.ext; ext x
          by_cases hx : x = a₀
          · subst hx; simp [hea₀]
          · simp [hx]
        right_inv := fun ⟨e', _⟩ => by
          apply Subtype.ext; ext x
          simp [x.2]
      }
      have hcard_sub : Fintype.card {x : α // x ≠ a₀} = Fintype.card {z : β // z ≠ y} := by
        simp [Fintype.card_subtype_compl, hcard]
      have hA''_card : A''.card = k := by
        have himg : A''.image Subtype.val = A' := by
          ext x
          simp only [A'', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hx => ⟨⟨x, fun h => ha₀ (h ▸ hx)⟩, hx, rfl⟩⟩
        rw [← hA'k, ← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      have hS''_card : S''.card = S.card - 1 := by
        have himg : S''.image Subtype.val = S.erase y := by
          ext z
          simp only [S'', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hz => ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, hz, rfl⟩⟩
        rw [← Finset.card_erase_of_mem hy, ← himg,
            Finset.card_image_of_injective _ Subtype.val_injective]
      have h1 := ih hcard_sub A'' S'' hA''_card
      rw [hS''_card] at h1
      have hsub_card : Fintype.card {x : α // x ≠ a₀} = Fintype.card α - 1 := by
        simp [Fintype.card_subtype_compl]
      rw [hsub_card] at h1
      rw [← Fintype.card_coe (Fy y), Fintype.card_congr hEquiv, h1]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    have hsub : Fintype.card α - 1 - k = Fintype.card α - (k + 1) := by omega
    have hdesc : S.card * (S.card - 1).descFactorial k = S.card.descFactorial (k + 1) := by
      cases hS : S.card with
      | zero => simp
      | succ m => exact (Nat.succ_descFactorial_succ m k).symm
    rw [hsub, ← mul_assoc, hdesc]

lemma card_equiv_maps_into {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β) (A : Finset α) (S : Finset β) :
    Fintype.card {e : α ≃ β // ∀ a ∈ A, e a ∈ S} =
      S.card.descFactorial A.card * Nat.factorial (Fintype.card α - A.card) :=
  card_equiv_maps_into_aux A.card hcard A S rfl

/-- Elementary ratio bound for sampling without replacement:
`(r.descFactorial t) / (u.descFactorial t) ≤ (r / u)^t` for `r ≤ u`, `t ≤ u`, `0 < u`. -/
lemma descFactorial_div_le_pow {r u t : ℕ} (hru : r ≤ u) (htu : t ≤ u) (hu : 0 < u) :
    (r.descFactorial t : ℝ) / (u.descFactorial t : ℝ) ≤ ((r : ℝ) / (u : ℝ)) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htu' : t ≤ u := Nat.le_of_succ_le htu
    have ih' := ih htu'
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    push_cast
    have hden_pos : (0 : ℝ) < (u.descFactorial t : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr htu'
    have hu_sub_pos : (0 : ℝ) < ((u - t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < u - t)
    have hfrac : ((r - t : ℕ) : ℝ) / ((u - t : ℕ) : ℝ) ≤ (r : ℝ) / (u : ℝ) := by
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
      rw [div_le_div_iff₀ hu_sub_pos huR]
      by_cases hrt : t ≤ r
      · rw [Nat.cast_sub hrt, Nat.cast_sub htu']
        have hruR : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hru
        have htR : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        nlinarith
      · have h0 : r - t = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [h0, Nat.cast_zero, zero_mul]
        positivity
    calc ((r - t : ℕ) : ℝ) * (r.descFactorial t : ℝ) / (((u - t : ℕ) : ℝ) * (u.descFactorial t : ℝ))
        = ((r - t : ℕ) : ℝ) / ((u - t : ℕ) : ℝ) * ((r.descFactorial t : ℝ) / (u.descFactorial t : ℝ)) := by ring
      _ ≤ ((r : ℝ) / (u : ℝ)) * ((r : ℝ) / (u : ℝ)) ^ t := by
          gcongr
      _ = ((r : ℝ) / (u : ℝ)) ^ t * ((r : ℝ) / (u : ℝ)) := mul_comm _ _

/-- Sampling-without-replacement exponential bound for bijections `Fin u ≃ β`:
if `B ⊆ β` has density at least `p` (`p * u ≤ B.card`), then the number of bijections
sending `A ⊆ Fin u` disjoint from `B` is at most `u! * exp(-p * A.card)`. -/
lemma card_equiv_avoid_le {β : Type*} [Fintype β] [DecidableEq β]
    {u : ℕ} (hu : 0 < u) (hcard : u = Fintype.card β)
    (A : Finset (Fin u)) (B : Finset β) {p : ℝ} (hpB : p * (u : ℝ) ≤ (B.card : ℝ)) :
    (Fintype.card {e : Fin u ≃ β // ∀ a ∈ A, e a ∉ B} : ℝ) ≤
      (Nat.factorial u : ℝ) * Real.exp (-p * (A.card : ℝ)) := by
  classical
  let S : Finset β := Finset.univ \ B
  have hcnt := card_equiv_maps_into (by simpa using hcard : Fintype.card (Fin u) = Fintype.card β) A S
  simp only [Fintype.card_fin] at hcnt
  have hcnt' : Fintype.card {e : Fin u ≃ β // ∀ a ∈ A, e a ∉ B} =
      S.card.descFactorial A.card * Nat.factorial (u - A.card) := by
    trans Fintype.card {e : Fin u ≃ β // ∀ a ∈ A, e a ∈ S}
    · exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => by simp [S])
    · convert hcnt
  rw [hcnt']
  have hAu : A.card ≤ u := by simpa using Finset.card_le_univ A
  have hBu : B.card ≤ u := hcard ▸ Finset.card_le_univ B
  have hScard : S.card = u - B.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← hcard]
  have hSu : S.card ≤ u := by omega
  have hfac : u.descFactorial A.card * Nat.factorial (u - A.card) = Nat.factorial u := by
    have hgen : ∀ k ≤ u, u.descFactorial k * (u - k).factorial = u.factorial := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hku : k ≤ u := Nat.le_of_succ_le hk
        rw [Nat.descFactorial_succ]
        have hstep : (u - k) * (u - (k + 1)).factorial = (u - k).factorial := by
          have : u - k = (u - (k + 1)) + 1 := by omega
          conv_lhs => rw [this]
          rw [← Nat.factorial_succ, ← this]
        calc (u - k) * u.descFactorial k * (u - (k + 1)).factorial
            = u.descFactorial k * ((u - k) * (u - (k + 1)).factorial) := by ring
          _ = u.descFactorial k * (u - k).factorial := by rw [hstep]
          _ = u.factorial := ih hku
    exact hgen A.card hAu
  have hdesc_pos : (0 : ℝ) < (u.descFactorial A.card : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hAu
  have hratio := descFactorial_div_le_pow hSu hAu hu
  have h1 : (S.card : ℝ) / (u : ℝ) ≤ 1 - p := by
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    rw [div_le_iff₀ huR, hScard, Nat.cast_sub hBu]
    linarith
  have h2 : (S.card : ℝ) / (u : ℝ) ≤ Real.exp (-p) :=
    h1.trans (by linarith [Real.add_one_le_exp (-p)])
  have hpow : ((S.card : ℝ) / (u : ℝ)) ^ A.card ≤ Real.exp (-p * (A.card : ℝ)) := by
    calc ((S.card : ℝ) / (u : ℝ)) ^ A.card
        ≤ (Real.exp (-p)) ^ A.card := pow_le_pow_left₀ (by positivity) h2 A.card
      _ = Real.exp ((A.card : ℝ) * (-p)) := (Real.exp_nat_mul (-p) A.card).symm
      _ = Real.exp (-p * (A.card : ℝ)) := by congr 1; ring
  have hdesc_le : (S.card.descFactorial A.card : ℝ) ≤
      (u.descFactorial A.card : ℝ) * Real.exp (-p * (A.card : ℝ)) := by
    rw [mul_comm, ← div_le_iff₀ hdesc_pos]
    exact hratio.trans hpow
  push_cast
  calc (S.card.descFactorial A.card : ℝ) * ((u - A.card).factorial : ℝ)
      ≤ ((u.descFactorial A.card : ℝ) * Real.exp (-p * (A.card : ℝ))) * ((u - A.card).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hdesc_le (Nat.cast_nonneg _)
    _ = ((u.descFactorial A.card * (u - A.card).factorial : ℕ) : ℝ) * Real.exp (-p * (A.card : ℝ)) := by
        push_cast; ring
    _ = (u.factorial : ℝ) * Real.exp (-p * (A.card : ℝ)) := by rw [hfac]

/-! ### Section 2: Finite System of Lines (Paper Section 15) -/

/-- Unified coordinate-equality counting lemma: if `S : Finset ι` and `src : ι → ι` maps every
`i ∈ S` outside `S`, then functions `f : ι → Fin g` satisfying `∀ i ∈ S, f i = f (src i)` have
cardinality `g ^ (|ι| - |S|)`, i.e. `card * g ^ |S| = |ι → Fin g|`. -/
lemma card_fun_eq_on_finset {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ℕ)
    (S : Finset ι) (src : ι → ι) (hsrc : ∀ i ∈ S, src i ∉ S) :
    Fintype.card {f : ι → Fin g // ∀ i ∈ S, f i = f (src i)} * g ^ S.card =
      Fintype.card (ι → Fin g) := by
  classical
  have hEquiv : {f : ι → Fin g // ∀ i ∈ S, f i = f (src i)} ≃ ({i : ι // i ∉ S} → Fin g) := {
    toFun := fun ⟨f, _⟩ x => f x.1
    invFun := fun h =>
      ⟨fun i => if hi : i ∈ S then h ⟨src i, hsrc i hi⟩ else h ⟨i, hi⟩,
       fun i hi => by
         have hnot : src i ∉ S := hsrc i hi
         simp [hi, hnot]⟩
    left_inv := fun ⟨f, hf⟩ => by
      apply Subtype.ext; funext i
      by_cases hi : i ∈ S
      · simp [hi, hf i hi]
      · simp [hi]
    right_inv := fun h => by
      funext x; simp [x.2]
  }
  rw [Fintype.card_congr hEquiv, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, ← pow_add]
  have hle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  rw [Nat.sub_add_cancel hle]

/-- A finite system of lines on `Fin g` with `2 * D` classes (indexed by `Bool × Fin D`)
of `s` groups each, satisfying Paper Section 15 properties (i) and (ii) for `(lam, K)`. -/
structure LineSystem (g D s : ℕ) (lam : ℝ) (K : ℕ) where
  L : ℕ
  line : Fin L → (Bool × Fin D) → Fin s → Fin g
  distinct_in_line : ∀ ℓ, Function.Injective (fun p : (Bool × Fin D) × Fin s => line ℓ p.1 p.2)
  linear : ∀ ℓ₁ ℓ₂ : Fin L, ℓ₁ ≠ ℓ₂ →
    ((Finset.univ.image (fun p : (Bool × Fin D) × Fin s => line ℓ₁ p.1 p.2)) ∩
     (Finset.univ.image (fun p : (Bool × Fin D) × Fin s => line ℓ₂ p.1 p.2))).card ≤ 1
  no_triangle : ∀ ℓ₁ ℓ₂ ℓ₃ : Fin L, ℓ₁ ≠ ℓ₂ → ℓ₂ ≠ ℓ₃ → ℓ₁ ≠ ℓ₃ →
    ∀ x y z : Fin g, x ≠ y → y ≠ z → x ≠ z →
    ¬ (x ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => line ℓ₁ p.1 p.2) ∧
       y ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => line ℓ₁ p.1 p.2) ∧
       y ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => line ℓ₂ p.1 p.2) ∧
       z ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => line ℓ₂ p.1 p.2) ∧
       z ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => line ℓ₃ p.1 p.2) ∧
       x ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => line ℓ₃ p.1 p.2))
  density : ∀ x : Fin g → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
    lam * (g : ℝ) ≤ ∑ j : Fin g, x j →
    K * g ≤ (Finset.univ.filter (fun ℓ : Fin L =>
      ∀ c : Bool × Fin D, (lam / 2) * (s : ℝ) ≤ ∑ i : Fin s, x (line ℓ c i))).card

/-- Helper: product-space cardinality bound for a fixed subset `I ⊆ Fin T` of independent trials
each having at most `B` bad outcomes out of `N` total outcomes. -/
lemma card_pi_all_bad {T : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (I : Finset (Fin T)) :
    Fintype.card {ω : Fin T → α // ∀ t ∈ I, P (ω t)} =
      (Fintype.card {a : α // P a}) ^ I.card * (Fintype.card α) ^ (T - I.card) := by
  classical
  let e : {ω : Fin T → α // ∀ t ∈ I, P (ω t)} ≃
      ((t : I) → {a : α // P a}) × ({t : Fin T // t ∉ I} → α) := {
    toFun := fun ⟨ω, hω⟩ => (fun t => ⟨ω t.1, hω t.1 t.2⟩, fun t => ω t.1)
    invFun := fun ⟨f, g⟩ =>
      ⟨fun t => if ht : t ∈ I then (f ⟨t, ht⟩).1 else g ⟨t, ht⟩,
       fun t ht => by simp only [ht, ↓reduceDIte]; exact (f ⟨t, ht⟩).2⟩
    left_inv := fun ⟨ω, _⟩ => by
      apply Subtype.ext; funext t
      by_cases ht : t ∈ I <;> simp [ht]
    right_inv := fun ⟨f, g⟩ => by
      apply Prod.ext
      · funext t; apply Subtype.ext; simp [t.2]
      · funext t; simp [t.2]
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Structural deletion bound 1 (self-collision within a line):
`∑ ω, #{t | ∃ p₁ ≠ p₂, ω t p₁ = ω t p₂} * g ≤ T * (2 D s)^2 * |Ω|`. -/
lemma sum_card_badSelf_le (T D s g : ℕ) :
    let Ω := Fin T → (Bool × Fin D) → Fin s → Fin g
    let badSelf (ω : Ω) (t : Fin T) : Prop :=
      ∃ p₁ p₂ : (Bool × Fin D) × Fin s, p₁ ≠ p₂ ∧ ω t p₁.1 p₁.2 = ω t p₂.1 p₂.2
    (∑ ω : Ω, (Finset.univ.filter (fun t => badSelf ω t)).card : ℕ) * g ≤
      T * (2 * D * s) ^ 2 * Fintype.card Ω := by
  classical
  intro Ω badSelf
  let Pos := (Bool × Fin D) × Fin s
  have hPos_card : Fintype.card Pos = 2 * D * s := by simp [Pos, mul_assoc]
  let flatEquiv : Ω ≃ ((Fin T × Pos) → Fin g) :=
    { toFun := fun ω x => ω x.1 x.2.1 x.2.2
      invFun := fun f t c i => f (t, (c, i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hswap : ∑ ω : Ω, (Finset.univ.filter (fun t => badSelf ω t)).card =
      ∑ t : Fin T, (Finset.univ.filter (fun ω : Ω => badSelf ω t)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap, Finset.sum_mul]
  calc ∑ t : Fin T, (Finset.univ.filter (fun ω : Ω => badSelf ω t)).card * g
      ≤ ∑ _t : Fin T, (2 * D * s) ^ 2 * Fintype.card Ω := by
        apply Finset.sum_le_sum; intro t _
        let Ev (pq : Pos × Pos) : Finset Ω :=
          if pq.1 ≠ pq.2 then Finset.univ.filter (fun ω : Ω => ω t pq.1.1 pq.1.2 = ω t pq.2.1 pq.2.2)
          else ∅
        have hsub : Finset.univ.filter (fun ω : Ω => badSelf ω t) ⊆
            (Finset.univ : Finset (Pos × Pos)).biUnion Ev := by
          intro ω hω
          obtain ⟨p₁, p₂, hne, heq⟩ := (Finset.mem_filter.mp hω).2
          exact Finset.mem_biUnion.mpr ⟨(p₁, p₂), Finset.mem_univ _, by simp [Ev, hne, heq]⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hterm : ∀ pq : Pos × Pos, (Ev pq).card * g ≤ Fintype.card Ω := by
          rintro ⟨p₁, p₂⟩
          dsimp only [Ev]
          split_ifs with hne
          · let S : Finset (Fin T × Pos) := {(t, p₂)}
            let src : Fin T × Pos → Fin T × Pos := fun _ => (t, p₁)
            have hsrc : ∀ i ∈ S, src i ∉ S := fun i hi => by
              simp only [S, Finset.mem_singleton] at hi ⊢
              exact fun h => hne (congrArg Prod.snd h)
            have hcnt := card_fun_eq_on_finset g S src hsrc
            simp only [S, Finset.card_singleton, pow_one] at hcnt
            have hcard_eq : (Finset.univ.filter (fun ω : Ω => ω t p₁.1 p₁.2 = ω t p₂.1 p₂.2)).card =
                Fintype.card {f : (Fin T × Pos) → Fin g // ∀ i ∈ S, f i = f (src i)} := by
              rw [← Fintype.card_subtype]
              refine Fintype.card_congr (Equiv.subtypeEquiv flatEquiv fun ω => ?_)
              constructor
              · intro h i hi
                rw [Finset.mem_singleton.mp hi]; exact h.symm
              · intro h; exact (h (t, p₂) (Finset.mem_singleton_self _)).symm
            have hEq : (Finset.univ.filter (fun ω : Ω => ω t p₁.1 p₁.2 = ω t p₂.1 p₂.2)).card * g =
                Fintype.card Ω := by
              rw [hcard_eq, Fintype.card_congr flatEquiv]
              convert hcnt
            exact hEq.le
          · simp
        calc (Finset.univ.filter (fun ω : Ω => badSelf ω t)).card * g
            ≤ (∑ pq : Pos × Pos, (Ev pq).card) * g := Nat.mul_le_mul_right g hle
          _ = ∑ pq : Pos × Pos, (Ev pq).card * g := Finset.sum_mul _ _ _
          _ ≤ ∑ _pq : Pos × Pos, Fintype.card Ω := Finset.sum_le_sum fun pq _ => hterm pq
          _ = (2 * D * s) ^ 2 * Fintype.card Ω := by simp [Fintype.card_prod, hPos_card, sq]
    _ = T * (2 * D * s) ^ 2 * Fintype.card Ω := by simp [mul_assoc]

/-- Structural deletion bound 2 (pair of lines sharing `≥ 2` groups). -/
lemma sum_card_badPair_le (T D s g : ℕ) :
    let Ω := Fin T → (Bool × Fin D) → Fin s → Fin g
    let badPair (ω : Ω) (t : Fin T) : Prop :=
      ∃ t' : Fin T, t' ≠ t ∧ ∃ p₁ p₂ q₁ q₂ : (Bool × Fin D) × Fin s, p₁ ≠ p₂ ∧ q₁ ≠ q₂ ∧
        ω t p₁.1 p₁.2 = ω t' q₁.1 q₁.2 ∧ ω t p₂.1 p₂.2 = ω t' q₂.1 q₂.2
    (∑ ω : Ω, (Finset.univ.filter (fun t => badPair ω t)).card : ℕ) * g ^ 2 ≤
      T ^ 2 * (2 * D * s) ^ 4 * Fintype.card Ω := by
  classical
  intro Ω badPair
  let Pos := (Bool × Fin D) × Fin s
  have hPos_card : Fintype.card Pos = 2 * D * s := by simp [Pos, mul_assoc]
  let flatEquiv : Ω ≃ ((Fin T × Pos) → Fin g) :=
    { toFun := fun ω x => ω x.1 x.2.1 x.2.2
      invFun := fun f t c i => f (t, (c, i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hswap : ∑ ω : Ω, (Finset.univ.filter (fun t => badPair ω t)).card =
      ∑ t : Fin T, (Finset.univ.filter (fun ω : Ω => badPair ω t)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap, Finset.sum_mul]
  let Idx := Fin T × (Pos × Pos) × (Pos × Pos)
  calc ∑ t : Fin T, (Finset.univ.filter (fun ω : Ω => badPair ω t)).card * g ^ 2
      ≤ ∑ _t : Fin T, T * (2 * D * s) ^ 4 * Fintype.card Ω := by
        apply Finset.sum_le_sum; intro t _
        let good (x : Idx) : Prop := x.1 ≠ t ∧ x.2.1.1 ≠ x.2.1.2 ∧ x.2.2.1 ≠ x.2.2.2
        let Ev (x : Idx) : Finset Ω :=
          if good x then Finset.univ.filter (fun ω : Ω =>
            ω t x.2.1.1.1 x.2.1.1.2 = ω x.1 x.2.2.1.1 x.2.2.1.2 ∧
            ω t x.2.1.2.1 x.2.1.2.2 = ω x.1 x.2.2.2.1 x.2.2.2.2)
          else ∅
        have hsub : Finset.univ.filter (fun ω : Ω => badPair ω t) ⊆
            (Finset.univ : Finset Idx).biUnion Ev := by
          intro ω hω
          obtain ⟨t', ht', p₁, p₂, q₁, q₂, hp, hq, he1, he2⟩ := (Finset.mem_filter.mp hω).2
          exact Finset.mem_biUnion.mpr ⟨(t', (p₁, p₂), (q₁, q₂)), Finset.mem_univ _, by
            simp [Ev, good, ht', hp, hq, he1, he2]⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hterm : ∀ x : Idx, (Ev x).card * g ^ 2 ≤ Fintype.card Ω := by
          rintro ⟨t', ⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩
          dsimp only [Ev]
          split_ifs with hg'
          · rcases hg' with ⟨ht', hp, hq⟩
            let S : Finset (Fin T × Pos) := {(t', q₁), (t', q₂)}
            have hS_card : S.card = 2 := Finset.card_pair (fun h => hq (congrArg Prod.snd h))
            let src : Fin T × Pos → Fin T × Pos := fun z =>
              if z = (t', q₁) then (t, p₁) else (t, p₂)
            have hsrc : ∀ i ∈ S, src i ∉ S := fun i _ => by
              dsimp only [src]
              split_ifs <;> simp [S, ht'.symm]
            have hcnt := card_fun_eq_on_finset g S src hsrc
            rw [hS_card] at hcnt
            have hqne : (t', q₂) ≠ (t', q₁) := fun h => hq (congrArg Prod.snd h).symm
            have hcard_eq : (Finset.univ.filter (fun ω : Ω =>
                  ω t p₁.1 p₁.2 = ω t' q₁.1 q₁.2 ∧ ω t p₂.1 p₂.2 = ω t' q₂.1 q₂.2)).card =
                Fintype.card {f : (Fin T × Pos) → Fin g // ∀ i ∈ S, f i = f (src i)} := by
              rw [← Fintype.card_subtype]
              refine Fintype.card_congr (Equiv.subtypeEquiv flatEquiv fun ω => ?_)
              constructor
              · rintro ⟨h1, h2⟩ i hi
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · simp [src, flatEquiv, h1]
                · rw [Finset.mem_singleton.mp hi']; simp [src, flatEquiv, hqne, h2]
              · intro h
                have h1 := h (t', q₁) (Finset.mem_insert_self _ _)
                have h2 := h (t', q₂) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                simp only [src, flatEquiv, ↓reduceIte, hqne] at h1 h2
                exact ⟨h1.symm, h2.symm⟩
            have hEq : (Finset.univ.filter (fun ω : Ω =>
                  ω t p₁.1 p₁.2 = ω t' q₁.1 q₁.2 ∧ ω t p₂.1 p₂.2 = ω t' q₂.1 q₂.2)).card * g ^ 2 =
                Fintype.card Ω := by
              rw [hcard_eq, Fintype.card_congr flatEquiv]
              convert hcnt
            exact hEq.le
          · simp
        calc (Finset.univ.filter (fun ω : Ω => badPair ω t)).card * g ^ 2
            ≤ (∑ x : Idx, (Ev x).card) * g ^ 2 := Nat.mul_le_mul_right _ hle
          _ = ∑ x : Idx, (Ev x).card * g ^ 2 := Finset.sum_mul _ _ _
          _ ≤ ∑ _x : Idx, Fintype.card Ω := Finset.sum_le_sum fun x _ => hterm x
          _ = T * (2 * D * s) ^ 4 * Fintype.card Ω := by
              simp only [Idx, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, hPos_card, smul_eq_mul]; ring
    _ = T ^ 2 * (2 * D * s) ^ 4 * Fintype.card Ω := by simp [sq, mul_assoc]

/-- Structural deletion bound 3 (Berge triangle of three distinct lines). -/
lemma sum_card_badTri_le (T D s g : ℕ) :
    let Ω := Fin T → (Bool × Fin D) → Fin s → Fin g
    let badTri (ω : Ω) (t : Fin T) : Prop :=
      ∃ t₂ t₃ : Fin T, t ≠ t₂ ∧ t₂ ≠ t₃ ∧ t ≠ t₃ ∧
        ∃ p₁ p₂ q₁ q₂ r₁ r₂ : (Bool × Fin D) × Fin s, p₁ ≠ p₂ ∧ q₁ ≠ q₂ ∧ r₁ ≠ r₂ ∧
          ω t p₂.1 p₂.2 = ω t₂ q₁.1 q₁.2 ∧
          ω t₂ q₂.1 q₂.2 = ω t₃ r₁.1 r₁.2 ∧
          ω t₃ r₂.1 r₂.2 = ω t p₁.1 p₁.2
    (∑ ω : Ω, (Finset.univ.filter (fun t => badTri ω t)).card : ℕ) * g ^ 3 ≤
      T ^ 3 * (2 * D * s) ^ 6 * Fintype.card Ω := by
  classical
  intro Ω badTri
  let Pos := (Bool × Fin D) × Fin s
  have hPos_card : Fintype.card Pos = 2 * D * s := by simp [Pos, mul_assoc]
  let flatEquiv : Ω ≃ ((Fin T × Pos) → Fin g) :=
    { toFun := fun ω x => ω x.1 x.2.1 x.2.2
      invFun := fun f t c i => f (t, (c, i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hswap : ∑ ω : Ω, (Finset.univ.filter (fun t => badTri ω t)).card =
      ∑ t : Fin T, (Finset.univ.filter (fun ω : Ω => badTri ω t)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap, Finset.sum_mul]
  let Idx := (Fin T × Fin T) × (Pos × Pos) × (Pos × Pos) × (Pos × Pos)
  calc ∑ t : Fin T, (Finset.univ.filter (fun ω : Ω => badTri ω t)).card * g ^ 3
      ≤ ∑ _t : Fin T, T ^ 2 * (2 * D * s) ^ 6 * Fintype.card Ω := by
        apply Finset.sum_le_sum; intro t _
        let good (x : Idx) : Prop :=
          t ≠ x.1.1 ∧ x.1.1 ≠ x.1.2 ∧ t ≠ x.1.2 ∧
          x.2.1.1 ≠ x.2.1.2 ∧ x.2.2.1.1 ≠ x.2.2.1.2 ∧ x.2.2.2.1 ≠ x.2.2.2.2
        let Ev (x : Idx) : Finset Ω :=
          if good x then Finset.univ.filter (fun ω : Ω =>
            ω t x.2.1.2.1 x.2.1.2.2 = ω x.1.1 x.2.2.1.1.1 x.2.2.1.1.2 ∧
            ω x.1.1 x.2.2.1.2.1 x.2.2.1.2.2 = ω x.1.2 x.2.2.2.1.1 x.2.2.2.1.2 ∧
            ω x.1.2 x.2.2.2.2.1 x.2.2.2.2.2 = ω t x.2.1.1.1 x.2.1.1.2)
          else ∅
        have hsub : Finset.univ.filter (fun ω : Ω => badTri ω t) ⊆
            (Finset.univ : Finset Idx).biUnion Ev := by
          intro ω hω
          obtain ⟨t₂, t₃, h12, h23, h13, p₁, p₂, q₁, q₂, r₁, r₂, hp, hq, hr, e1, e2, e3⟩ :=
            (Finset.mem_filter.mp hω).2
          exact Finset.mem_biUnion.mpr ⟨((t₂, t₃), (p₁, p₂), (q₁, q₂), (r₁, r₂)), Finset.mem_univ _, by
            simp [Ev, good, h12, h23, h13, hp, hq, hr, e1, e2, e3]⟩
        have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hterm : ∀ x : Idx, (Ev x).card * g ^ 3 ≤ Fintype.card Ω := by
          rintro ⟨⟨t₂, t₃⟩, ⟨p₁, p₂⟩, ⟨q₁, q₂⟩, ⟨r₁, r₂⟩⟩
          dsimp only [Ev]
          split_ifs with hg'
          · rcases hg' with ⟨h12, h23, h13, hp, hq, hr⟩
            let S : Finset (Fin T × Pos) := {(t₂, q₁), (t₃, r₁), (t, p₁)}
            have hS_card : S.card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair]
              · exact fun h => h13 (congrArg Prod.fst h).symm
              · simp [h23, h12.symm]
            let src : Fin T × Pos → Fin T × Pos := fun z =>
              if z = (t₂, q₁) then (t, p₂)
              else if z = (t₃, r₁) then (t₂, q₂)
              else (t₃, r₂)
            have hsrc : ∀ i ∈ S, src i ∉ S := fun i _ => by
              dsimp only [src]
              split_ifs
              · simp [S, h12, h13, hp.symm]
              · simp [S, h12.symm, h23, hq.symm]
              · simp [S, h13.symm, h23.symm, hr.symm]
            have hcnt := card_fun_eq_on_finset g S src hsrc
            rw [hS_card] at hcnt
            have hne1 : (t₃, r₁) ≠ (t₂, q₁) := fun h => h23 (congrArg Prod.fst h).symm
            have hne2 : (t, p₁) ≠ (t₂, q₁) := fun h => h12 (congrArg Prod.fst h)
            have hne3 : (t, p₁) ≠ (t₃, r₁) := fun h => h13 (congrArg Prod.fst h)
            have hcard_eq : (Finset.univ.filter (fun ω : Ω =>
                  ω t p₂.1 p₂.2 = ω t₂ q₁.1 q₁.2 ∧
                  ω t₂ q₂.1 q₂.2 = ω t₃ r₁.1 r₁.2 ∧
                  ω t₃ r₂.1 r₂.2 = ω t p₁.1 p₁.2)).card =
                Fintype.card {f : (Fin T × Pos) → Fin g // ∀ i ∈ S, f i = f (src i)} := by
              rw [← Fintype.card_subtype]
              refine Fintype.card_congr (Equiv.subtypeEquiv flatEquiv fun ω => ?_)
              constructor
              · rintro ⟨e1, e2, e3⟩ i hi
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · simp [src, flatEquiv, e1]
                · rcases Finset.mem_insert.mp hi' with rfl | hi''
                  · simp [src, flatEquiv, hne1, e2]
                  · rw [Finset.mem_singleton.mp hi'']; simp [src, flatEquiv, hne2, hne3, e3]
              · intro h
                have h1 := h (t₂, q₁) (Finset.mem_insert_self _ _)
                have h2 := h (t₃, r₁) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                have h3 := h (t, p₁) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                simp only [src, flatEquiv, ↓reduceIte, hne1, hne2, hne3] at h1 h2 h3
                exact ⟨h1.symm, h2.symm, h3.symm⟩
            have hEq : (Finset.univ.filter (fun ω : Ω =>
                  ω t p₂.1 p₂.2 = ω t₂ q₁.1 q₁.2 ∧
                  ω t₂ q₂.1 q₂.2 = ω t₃ r₁.1 r₁.2 ∧
                  ω t₃ r₂.1 r₂.2 = ω t p₁.1 p₁.2)).card * g ^ 3 =
                Fintype.card Ω := by
              rw [hcard_eq, Fintype.card_congr flatEquiv]
              convert hcnt
            exact hEq.le
          · simp
        calc (Finset.univ.filter (fun ω : Ω => badTri ω t)).card * g ^ 3
            ≤ (∑ x : Idx, (Ev x).card) * g ^ 3 := Nat.mul_le_mul_right _ hle
          _ = ∑ x : Idx, (Ev x).card * g ^ 3 := Finset.sum_mul _ _ _
          _ ≤ ∑ _x : Idx, Fintype.card Ω := Finset.sum_le_sum fun x _ => hterm x
          _ = T ^ 2 * (2 * D * s) ^ 6 * Fintype.card Ω := by
              simp only [Idx, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, hPos_card, smul_eq_mul]; ring
    _ = T ^ 3 * (2 * D * s) ^ 6 * Fintype.card Ω := by simp [pow_succ, mul_assoc]

/-- Per-line Hoeffding union bound across `Bool × Fin D` classes for a `[0, 1]`-valued vector
with mean at least `3 * lam / 4`. -/
lemma card_oneLine_fail_le {D s g : ℕ} (hD : 1 ≤ D) (hs : 0 < s) (hg : 0 < g)
    {lam : ℝ} (hlam : 0 < lam) (x : Fin g → ℝ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hsumx : (3 * lam / 4) * (g : ℝ) ≤ ∑ j : Fin g, x j) :
    let OneLine := (Bool × Fin D) → Fin s → Fin g
    (Fintype.card {f : OneLine // ∃ c : Bool × Fin D, (∑ i : Fin s, x (f c i)) / (s : ℝ) < lam / 2} : ℝ) ≤
      (Fintype.card OneLine : ℝ) * (((2 * D : ℕ) : ℝ) * Real.exp (-(s : ℝ) * lam ^ 2 / 8)) := by
  classical
  intro OneLine
  have hμ_ge : 3 * lam / 4 ≤ (∑ j : Fin g, x j) / (g : ℝ) := by
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    rwa [le_div_iff₀ hgR]
  have hsub : Finset.univ.filter (fun f : OneLine =>
        ∃ c : Bool × Fin D, (∑ i : Fin s, x (f c i)) / (s : ℝ) < lam / 2) ⊆
      (Finset.univ : Finset (Bool × Fin D)).biUnion (fun c =>
        Finset.univ.filter (fun f : OneLine =>
          (∑ i : Fin s, x (f c i)) / (s : ℝ) ≤ (∑ j : Fin g, x j) / (g : ℝ) - lam / 4)) := by
    intro f hf
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  have hcard_c : ∀ c : Bool × Fin D,
      ((Finset.univ.filter (fun f : OneLine =>
        (∑ i : Fin s, x (f c i)) / (s : ℝ) ≤ (∑ j : Fin g, x j) / (g : ℝ) - lam / 4)).card : ℝ) ≤
      (Fintype.card OneLine : ℝ) * Real.exp (-(s : ℝ) * lam ^ 2 / 8) := by
    intro c
    let P_c (h : Fin s → Fin g) : Prop :=
      (∑ i : Fin s, x (h i)) / (s : ℝ) ≤ (∑ j : Fin g, x j) / (g : ℝ) - lam / 4
    let eSplit : {f : OneLine // P_c (f c)} ≃
        {h : Fin s → Fin g // P_c h} × ({c' : Bool × Fin D // c' ≠ c} → (Fin s → Fin g)) := {
      toFun := fun ⟨f, hf⟩ => (⟨f c, hf⟩, fun c' => f c'.1)
      invFun := fun ⟨⟨h, hh⟩, rest⟩ =>
        ⟨fun c' => if hc' : c' = c then h else rest ⟨c', hc'⟩, by simp [hh]⟩
      left_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext; funext c'
        by_cases hc' : c' = c
        · subst hc'; simp
        · simp [hc']
      right_inv := fun ⟨⟨h, _⟩, rest⟩ => by
        apply Prod.ext
        · apply Subtype.ext; simp
        · funext c'; simp [c'.2]
    }
    have hcard_eq : (Finset.univ.filter (fun f : OneLine => P_c (f c))).card =
        (Finset.univ.filter (fun h : Fin s → Fin g => P_c h)).card *
          (g ^ s) ^ (2 * D - 1) := by
      rw [← Fintype.card_subtype, Fintype.card_congr eSplit, Fintype.card_prod,
          Fintype.card_subtype, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_subtype_compl]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_unique]
    have hOneLine_card : Fintype.card OneLine = g ^ s * (g ^ s) ^ (2 * D - 1) := by
      have h1 : Fintype.card OneLine = (g ^ s) ^ (2 * D) := by
        simp only [OneLine, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rw [h1, ← pow_succ']
      congr 1; omega
    have hhoeff := hoeffding_lower_tail hg hs x hx (by linarith : 0 ≤ lam / 4)
    have hexp_eq : -2 * (s : ℝ) * (lam / 4) ^ 2 = -(s : ℝ) * lam ^ 2 / 8 := by ring
    rw [hexp_eq] at hhoeff
    rw [hcard_eq, hOneLine_card]
    push_cast
    calc ((Finset.univ.filter (fun h : Fin s → Fin g => P_c h)).card : ℝ) *
            ((g : ℝ) ^ s) ^ (2 * D - 1)
        ≤ ((g : ℝ) ^ s * Real.exp (-(s : ℝ) * lam ^ 2 / 8)) * ((g : ℝ) ^ s) ^ (2 * D - 1) :=
          mul_le_mul_of_nonneg_right hhoeff (by positivity)
      _ = (g : ℝ) ^ s * ((g : ℝ) ^ s) ^ (2 * D - 1) * Real.exp (-(s : ℝ) * lam ^ 2 / 8) := by ring
  rw [Fintype.card_subtype]
  calc ((Finset.univ.filter (fun f : OneLine =>
          ∃ c : Bool × Fin D, (∑ i : Fin s, x (f c i)) / (s : ℝ) < lam / 2)).card : ℝ)
      ≤ (((Finset.univ : Finset (Bool × Fin D)).biUnion (fun c =>
          Finset.univ.filter (fun f : OneLine =>
            (∑ i : Fin s, x (f c i)) / (s : ℝ) ≤ (∑ j : Fin g, x j) / (g : ℝ) - lam / 4))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ c : Bool × Fin D, ((Finset.univ.filter (fun f : OneLine =>
          (∑ i : Fin s, x (f c i)) / (s : ℝ) ≤ (∑ j : Fin g, x j) / (g : ℝ) - lam / 4)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c : Bool × Fin D, (Fintype.card OneLine : ℝ) * Real.exp (-(s : ℝ) * lam ^ 2 / 8) :=
        Finset.sum_le_sum fun c _ => hcard_c c
    _ = (Fintype.card OneLine : ℝ) * (((2 * D : ℕ) : ℝ) * Real.exp (-(s : ℝ) * lam ^ 2 / 8)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Paper Section 15 (Existence of Finite System of Lines):
For any `0 < lam`, `1 ≤ D`, `1 ≤ K`, and minimum class size `1 ≤ s₀`, there exist `s ≥ s₀`
and `g ≥ 1` admitting a `LineSystem g D s lam K`. -/
theorem exists_lineSystem {lam : ℝ} (hlam : 0 < lam) {D K s₀ : ℕ}
    (hD : 1 ≤ D) (hK : 1 ≤ K) (hs₀ : 1 ≤ s₀) :
    ∃ s ≥ s₀, ∃ g ≥ 1, Nonempty (LineSystem g D s lam K) := by
  classical
  -- Step 1: Discretization resolution `M ≥ 4 / lam` so `1 / M ≤ lam / 4`.
  let M : ℕ := max 1 (Nat.ceil (4 / lam))
  have hM_pos : 1 ≤ M := le_max_left _ _
  have hM_ge : 4 / lam ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil (4 / lam)) (by exact_mod_cast le_max_right 1 (Nat.ceil (4 / lam)))
  have hM_inv : (1 : ℝ) / (M : ℝ) ≤ lam / 4 := by
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    rw [div_le_div_iff₀ hMR (by norm_num : (0 : ℝ) < 4)]
    have := (div_le_iff₀ hlam).mp hM_ge
    linarith
  -- Step 2: Choose `s ≥ s₀` large enough so that `(M + 1) * 2^(4*K) * q^K ≤ 1/2`
  -- where `q = 2 * D * exp(-s * lam^2 / 8)`.
  let A : ℝ := ((M + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * K)) * ((2 * D : ℕ) : ℝ) ^ K
  have hA_pos : 0 < A := by
    have hD_pos : (0 : ℝ) < ((2 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * D)
    positivity
  have hlam2_pos : 0 < (K : ℝ) * (lam ^ 2 / 8) := by
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    positivity
  obtain ⟨s₁, hs₁⟩ := exists_nat_gt (Real.log (2 * A) / ((K : ℝ) * (lam ^ 2 / 8)))
  let s : ℕ := max s₀ s₁
  have hs_ge_s₀ : s₀ ≤ s := le_max_left _ _
  have hs_pos : 0 < s := by omega
  let q : ℝ := ((2 * D : ℕ) : ℝ) * Real.exp (-(s : ℝ) * lam ^ 2 / 8)
  have hq_nonneg : 0 ≤ q := by positivity
  have hAq_le : ((M + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * K)) * q ^ K ≤ 1 / 2 := by
    have hs_gt : Real.log (2 * A) / ((K : ℝ) * (lam ^ 2 / 8)) < (s : ℝ) :=
      lt_of_lt_of_le hs₁ (by exact_mod_cast le_max_right s₀ s₁)
    have hlog_lt : Real.log (2 * A) < (s : ℝ) * ((K : ℝ) * (lam ^ 2 / 8)) :=
      (div_lt_iff₀ hlam2_pos).mp hs_gt
    have hexp_lt : 2 * A < Real.exp ((s : ℝ) * ((K : ℝ) * (lam ^ 2 / 8))) := by
      have := Real.exp_lt_exp.mpr hlog_lt
      rwa [Real.exp_log (by positivity : 0 < 2 * A)] at this
    have hqK : q ^ K = ((2 * D : ℕ) : ℝ) ^ K * Real.exp (-((s : ℝ) * ((K : ℝ) * (lam ^ 2 / 8)))) := by
      dsimp only [q]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hqK]
    have hlhs : ((M + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * K)) *
        (((2 * D : ℕ) : ℝ) ^ K * Real.exp (-((s : ℝ) * ((K : ℝ) * (lam ^ 2 / 8))))) =
        A * Real.exp (-((s : ℝ) * ((K : ℝ) * (lam ^ 2 / 8)))) := by
      dsimp only [A]; ring
    rw [hlhs, Real.exp_neg]
    have hEpos : 0 < Real.exp ((s : ℝ) * ((K : ℝ) * (lam ^ 2 / 8))) := Real.exp_pos _
    rw [mul_inv_le_iff₀ hEpos]
    linarith
  -- Step 3: Choose `g ≥ 1` large enough so that `2 * C_struct < K * g`.
  let P_sz : ℕ := 2 * D * s
  let C_struct : ℕ := (4 * K) * P_sz ^ 2 + (4 * K) ^ 2 * P_sz ^ 4 + (4 * K) ^ 3 * P_sz ^ 6
  let g : ℕ := max 1 (2 * C_struct + 1)
  have hg_pos : 1 ≤ g := le_max_left _ _
  have hg_big : 2 * C_struct < K * g := by
    have h1 : 2 * C_struct + 1 ≤ g := le_max_right _ _
    have h2 : g ≤ K * g := Nat.le_mul_of_pos_left g hK
    omega
  refine ⟨s, hs_ge_s₀, g, hg_pos, ?_⟩
  -- Step 4: Sample `T = 4 * K * g` lines uniformly in `Ω = Fin T → (Bool × Fin D) → Fin s → Fin g`.
  let T : ℕ := 4 * K * g
  let OneLine := (Bool × Fin D) → Fin s → Fin g
  let Ω := Fin T → OneLine
  let Pos := (Bool × Fin D) × Fin s
  have hΩ_card_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : 0 < Fintype.card Ω := by
      simp only [Ω, OneLine, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
      exact Nat.pow_pos (Nat.pow_pos (Nat.pow_pos (by omega : 0 < g)))
    exact_mod_cast this
  let badSelf (ω : Ω) (t : Fin T) : Prop :=
    ∃ p₁ p₂ : Pos, p₁ ≠ p₂ ∧ ω t p₁.1 p₁.2 = ω t p₂.1 p₂.2
  let badPair (ω : Ω) (t : Fin T) : Prop :=
    ∃ t' : Fin T, t' ≠ t ∧ ∃ p₁ p₂ q₁ q₂ : Pos, p₁ ≠ p₂ ∧ q₁ ≠ q₂ ∧
      ω t p₁.1 p₁.2 = ω t' q₁.1 q₁.2 ∧ ω t p₂.1 p₂.2 = ω t' q₂.1 q₂.2
  let badTri (ω : Ω) (t : Fin T) : Prop :=
    ∃ t₂ t₃ : Fin T, t ≠ t₂ ∧ t₂ ≠ t₃ ∧ t ≠ t₃ ∧
      ∃ p₁ p₂ q₁ q₂ r₁ r₂ : Pos, p₁ ≠ p₂ ∧ q₁ ≠ q₂ ∧ r₁ ≠ r₂ ∧
        ω t p₂.1 p₂.2 = ω t₂ q₁.1 q₁.2 ∧
        ω t₂ q₂.1 q₂.2 = ω t₃ r₁.1 r₁.2 ∧
        ω t₃ r₂.1 r₂.2 = ω t p₁.1 p₁.2
  let del (ω : Ω) : Finset (Fin T) :=
    Finset.univ.filter (fun t => badSelf ω t ∨ badPair ω t ∨ badTri ω t)
  have hsum_self : (∑ ω : Ω, (Finset.univ.filter (fun t => badSelf ω t)).card : ℕ) * g ≤
      T * P_sz ^ 2 * Fintype.card Ω := sum_card_badSelf_le T D s g
  have hsum_pair : (∑ ω : Ω, (Finset.univ.filter (fun t => badPair ω t)).card : ℕ) * g ^ 2 ≤
      T ^ 2 * P_sz ^ 4 * Fintype.card Ω := sum_card_badPair_le T D s g
  have hsum_tri : (∑ ω : Ω, (Finset.univ.filter (fun t => badTri ω t)).card : ℕ) * g ^ 3 ≤
      T ^ 3 * P_sz ^ 6 * Fintype.card Ω := sum_card_badTri_le T D s g
  -- Combine expected deletions and apply Markov to bound `card {ω | K * g ≤ (del ω).card} < |Ω| / 2`.
  have hdel_le_sum : ∀ ω : Ω, (del ω).card ≤
      (Finset.univ.filter (fun t => badSelf ω t)).card +
      (Finset.univ.filter (fun t => badPair ω t)).card +
      (Finset.univ.filter (fun t => badTri ω t)).card := by
    intro ω
    have hsub : del ω ⊆
        (Finset.univ.filter (fun t => badSelf ω t)) ∪
        (Finset.univ.filter (fun t => badPair ω t)) ∪
        (Finset.univ.filter (fun t => badTri ω t)) := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hsum_del_nat : (∑ ω : Ω, (del ω).card) ≤ C_struct * Fintype.card Ω := by
    have h1 : (∑ ω : Ω, (Finset.univ.filter (fun t => badSelf ω t)).card) ≤
        (4 * K * P_sz ^ 2) * Fintype.card Ω := by
      refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < g)
      calc (∑ ω : Ω, (Finset.univ.filter (fun t => badSelf ω t)).card) * g
          ≤ T * P_sz ^ 2 * Fintype.card Ω := hsum_self
        _ = 4 * K * P_sz ^ 2 * Fintype.card Ω * g := by dsimp only [T]; ring
    have h2 : (∑ ω : Ω, (Finset.univ.filter (fun t => badPair ω t)).card) ≤
        ((4 * K) ^ 2 * P_sz ^ 4) * Fintype.card Ω := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by omega : 0 < g) : 0 < g ^ 2)
      calc (∑ ω : Ω, (Finset.univ.filter (fun t => badPair ω t)).card) * g ^ 2
          ≤ T ^ 2 * P_sz ^ 4 * Fintype.card Ω := hsum_pair
        _ = (4 * K) ^ 2 * P_sz ^ 4 * Fintype.card Ω * g ^ 2 := by dsimp only [T]; ring
    have h3 : (∑ ω : Ω, (Finset.univ.filter (fun t => badTri ω t)).card) ≤
        ((4 * K) ^ 3 * P_sz ^ 6) * Fintype.card Ω := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by omega : 0 < g) : 0 < g ^ 3)
      calc (∑ ω : Ω, (Finset.univ.filter (fun t => badTri ω t)).card) * g ^ 3
          ≤ T ^ 3 * P_sz ^ 6 * Fintype.card Ω := hsum_tri
        _ = (4 * K) ^ 3 * P_sz ^ 6 * Fintype.card Ω * g ^ 3 := by dsimp only [T]; ring
    calc ∑ ω : Ω, (del ω).card
        ≤ ∑ ω : Ω, ((Finset.univ.filter (fun t => badSelf ω t)).card +
            (Finset.univ.filter (fun t => badPair ω t)).card +
            (Finset.univ.filter (fun t => badTri ω t)).card) :=
          Finset.sum_le_sum fun ω _ => hdel_le_sum ω
      _ = (∑ ω : Ω, (Finset.univ.filter (fun t => badSelf ω t)).card) +
          (∑ ω : Ω, (Finset.univ.filter (fun t => badPair ω t)).card) +
          (∑ ω : Ω, (Finset.univ.filter (fun t => badTri ω t)).card) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ C_struct * Fintype.card Ω := by
          dsimp only [C_struct]; linarith
  have hsum_del : (∑ ω : Ω, ((del ω).card : ℝ)) ≤ (C_struct : ℝ) * (Fintype.card Ω : ℝ) := by
    exact_mod_cast hsum_del_nat
  have hbad_struct : ((Finset.univ.filter (fun ω : Ω => K * g ≤ (del ω).card)).card : ℝ) <
      (Fintype.card Ω : ℝ) / 2 := by
    have hmarkov := card_filter_mul_le_sum (Finset.univ : Finset Ω)
      (fun ω => ((del ω).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) ((K * g : ℕ) : ℝ)
    have hfilt_eq : Finset.univ.filter (fun ω : Ω => ((K * g : ℕ) : ℝ) ≤ ((del ω).card : ℝ)) =
        Finset.univ.filter (fun ω : Ω => K * g ≤ (del ω).card) := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_le]
    rw [hfilt_eq] at hmarkov
    have hcomb := hmarkov.trans hsum_del
    have hbigR : 2 * (C_struct : ℝ) < ((K * g : ℕ) : ℝ) := by exact_mod_cast hg_big
    have hKg_pos : (0 : ℝ) < ((K * g : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK hg_pos
    nlinarith
  -- Step 5: Bound bad density event over discretized vectors `v : Fin g → Fin (M + 1)`.
  let xVec (v : Fin g → Fin (M + 1)) : Fin g → ℝ := fun j => (v j : ℝ) / (M : ℝ)
  let lineFail (v : Fin g → Fin (M + 1)) (f : OneLine) : Prop :=
    ∃ c : Bool × Fin D, (∑ i : Fin s, xVec v (f c i)) / (s : ℝ) < lam / 2
  let badVec (ω : Ω) : Prop :=
    ∃ v : Fin g → Fin (M + 1),
      (3 * lam / 4) * (g : ℝ) ≤ ∑ j : Fin g, xVec v j ∧
      K * g ≤ (Finset.univ.filter (fun t : Fin T => lineFail v (ω t))).card
  -- For one fixed high-mean discretized vector `v`, bound `card {f : OneLine // lineFail v f}`.
  have hone_line_fail : ∀ v : Fin g → Fin (M + 1),
      (3 * lam / 4) * (g : ℝ) ≤ ∑ j : Fin g, xVec v j →
      (Fintype.card {f : OneLine // lineFail v f} : ℝ) ≤ (Fintype.card OneLine : ℝ) * q := by
    intro v hv
    have hx_bounds : ∀ j : Fin g, 0 ≤ xVec v j ∧ xVec v j ≤ 1 := fun j => by
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hMR]
      exact_mod_cast Nat.le_of_lt_succ (v j).isLt
    exact card_oneLine_fail_le hD hs_pos (by omega : 0 < g) hlam (xVec v) hx_bounds hv
  -- Union bound over `I` of size `K * g` and over all `(M + 1)^g` vectors `v`.
  have hbad_vec : ((Finset.univ.filter (fun ω : Ω => badVec ω)).card : ℝ) ≤
      (Fintype.card Ω : ℝ) / 2 := by
    let HighV : Finset (Fin g → Fin (M + 1)) :=
      Finset.univ.filter (fun v => (3 * lam / 4) * (g : ℝ) ≤ ∑ j : Fin g, xVec v j)
    have hsubV : Finset.univ.filter (fun ω : Ω => badVec ω) ⊆
        HighV.biUnion (fun v =>
          Finset.univ.filter (fun ω : Ω =>
            K * g ≤ (Finset.univ.filter (fun t : Fin T => lineFail v (ω t))).card)) := by
      intro ω hω
      obtain ⟨v, hv, hcnt⟩ := (Finset.mem_filter.mp hω).2
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt⟩⟩
    have hperV : ∀ v ∈ HighV,
        ((Finset.univ.filter (fun ω : Ω =>
          K * g ≤ (Finset.univ.filter (fun t : Fin T => lineFail v (ω t))).card)).card : ℝ) ≤
        (Fintype.card Ω : ℝ) * ((2 : ℝ) ^ T * q ^ (K * g)) := by
      intro v hv
      have hv' : (3 * lam / 4) * (g : ℝ) ≤ ∑ j : Fin g, xVec v j := (Finset.mem_filter.mp hv).2
      let PowKg : Finset (Finset (Fin T)) :=
        (Finset.univ : Finset (Fin T)).powerset.filter (fun I => I.card = K * g)
      have hsubI : Finset.univ.filter (fun ω : Ω =>
            K * g ≤ (Finset.univ.filter (fun t : Fin T => lineFail v (ω t))).card) ⊆
          PowKg.biUnion (fun I => Finset.univ.filter (fun ω : Ω => ∀ t ∈ I, lineFail v (ω t))) := by
        intro ω hω
        have hcnt := (Finset.mem_filter.mp hω).2
        obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hcnt
        refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hIcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => (Finset.mem_filter.mp (hIsub ht)).2⟩⟩
      have hperI : ∀ I ∈ PowKg,
          ((Finset.univ.filter (fun ω : Ω => ∀ t ∈ I, lineFail v (ω t))).card : ℝ) ≤
          (Fintype.card Ω : ℝ) * q ^ (K * g) := by
        intro I hI
        have hIcard : I.card = K * g := (Finset.mem_filter.mp hI).2
        rw [← Fintype.card_subtype, card_pi_all_bad (lineFail v) I, hIcard]
        push_cast
        have h1 := hone_line_fail v hv'
        have hΩ_eq : (Fintype.card Ω : ℝ) = (Fintype.card OneLine : ℝ) ^ T := by
          simp [Ω]
        have hKg_le_T : K * g ≤ T := by
          have hT4 : T = 4 * (K * g) := by dsimp only [T]; ring
          omega
        calc (Fintype.card {a : OneLine // lineFail v a} : ℝ) ^ (K * g) *
                (Fintype.card OneLine : ℝ) ^ (T - K * g)
            ≤ ((Fintype.card OneLine : ℝ) * q) ^ (K * g) *
                (Fintype.card OneLine : ℝ) ^ (T - K * g) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _) (by positivity)
          _ = (Fintype.card OneLine : ℝ) ^ (K * g + (T - K * g)) * q ^ (K * g) := by
              rw [mul_pow, pow_add]; ring
          _ = (Fintype.card Ω : ℝ) * q ^ (K * g) := by
              rw [Nat.add_sub_of_le hKg_le_T, hΩ_eq]
      have hPow_le : (PowKg.card : ℝ) ≤ (2 : ℝ) ^ T := by
        have h1 : PowKg.card ≤ ((Finset.univ : Finset (Fin T)).powerset).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at h1
        exact_mod_cast h1
      calc ((Finset.univ.filter (fun ω : Ω =>
              K * g ≤ (Finset.univ.filter (fun t : Fin T => lineFail v (ω t))).card)).card : ℝ)
          ≤ ((PowKg.biUnion (fun I => Finset.univ.filter (fun ω : Ω => ∀ t ∈ I, lineFail v (ω t)))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsubI
        _ ≤ ∑ I ∈ PowKg, ((Finset.univ.filter (fun ω : Ω => ∀ t ∈ I, lineFail v (ω t))).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _I ∈ PowKg, (Fintype.card Ω : ℝ) * q ^ (K * g) := Finset.sum_le_sum hperI
        _ = (PowKg.card : ℝ) * ((Fintype.card Ω : ℝ) * q ^ (K * g)) := by simp
        _ ≤ (2 : ℝ) ^ T * ((Fintype.card Ω : ℝ) * q ^ (K * g)) :=
            mul_le_mul_of_nonneg_right hPow_le (by positivity)
        _ = (Fintype.card Ω : ℝ) * ((2 : ℝ) ^ T * q ^ (K * g)) := by ring
    have hHighV_le : (HighV.card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ g := by
      have h1 : HighV.card ≤ Fintype.card (Fin g → Fin (M + 1)) := Finset.card_le_univ HighV
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hpow_half : (((M + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * K)) * q ^ K) ^ g ≤ 1 / 2 := by
      calc (((M + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * K)) * q ^ K) ^ g
          ≤ (1 / 2 : ℝ) ^ g := pow_le_pow_left₀ (by positivity) hAq_le g
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hg_pos
        _ = 1 / 2 := pow_one _
    calc ((Finset.univ.filter (fun ω : Ω => badVec ω)).card : ℝ)
        ≤ ((HighV.biUnion (fun v => Finset.univ.filter (fun ω : Ω =>
            K * g ≤ (Finset.univ.filter (fun t : Fin T => lineFail v (ω t))).card))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsubV
      _ ≤ ∑ v ∈ HighV, ((Finset.univ.filter (fun ω : Ω =>
            K * g ≤ (Finset.univ.filter (fun t : Fin T => lineFail v (ω t))).card)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ HighV, (Fintype.card Ω : ℝ) * ((2 : ℝ) ^ T * q ^ (K * g)) := Finset.sum_le_sum hperV
      _ = (HighV.card : ℝ) * ((Fintype.card Ω : ℝ) * ((2 : ℝ) ^ T * q ^ (K * g))) := by simp
      _ ≤ ((M + 1 : ℕ) : ℝ) ^ g * ((Fintype.card Ω : ℝ) * ((2 : ℝ) ^ T * q ^ (K * g))) :=
          mul_le_mul_of_nonneg_right hHighV_le (by positivity)
      _ = (Fintype.card Ω : ℝ) * (((M + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * K)) * q ^ K) ^ g := by
          have h2T : (2 : ℝ) ^ T = ((2 : ℝ) ^ (4 * K)) ^ g := by dsimp only [T]; rw [← pow_mul]
          have hqKg : q ^ (K * g) = (q ^ K) ^ g := by rw [pow_mul]
          rw [h2T, hqKg, mul_pow, mul_pow]; ring
      _ ≤ (Fintype.card Ω : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hpow_half (le_of_lt hΩ_card_pos)
      _ = (Fintype.card Ω : ℝ) / 2 := by ring
  -- Step 6: Combine both bad events (`< |Ω|/2 + |Ω|/2 = |Ω|`) to extract a good `ω : Ω`!
  have hex_good : ∃ ω : Ω, ¬ badVec ω ∧ (del ω).card < K * g := by
    let BadAll : Finset Ω :=
      (Finset.univ.filter (fun ω : Ω => badVec ω)) ∪
      (Finset.univ.filter (fun ω : Ω => K * g ≤ (del ω).card))
    have hBad_lt : (BadAll.card : ℝ) < (Fintype.card Ω : ℝ) := by
      have h1 : (BadAll.card : ℝ) ≤
          ((Finset.univ.filter (fun ω : Ω => badVec ω)).card : ℝ) +
          ((Finset.univ.filter (fun ω : Ω => K * g ≤ (del ω).card)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      linarith
    have hBad_lt_nat : BadAll.card < (Finset.univ : Finset Ω).card := by
      rw [Finset.card_univ]; exact_mod_cast hBad_lt
    obtain ⟨ω, _, hωnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt_nat
    simp only [BadAll, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hωnot
    exact ⟨ω, hωnot.1, Nat.lt_of_not_le hωnot.2⟩
  obtain ⟨ω, hnot_badVec, hdel_lt⟩ := hex_good
  -- Step 7: Keep all surviving lines `Keep = univ \ del ω` and package as `LineSystem g D s lam K`.
  let Keep : Finset (Fin T) := Finset.univ \ del ω
  obtain ⟨eKeep⟩ : Nonempty (Fin Keep.card ≃ Keep) := ⟨Keep.equivFin.symm⟩
  have hkeep_not_del : ∀ ℓ : Fin Keep.card, (eKeep ℓ).1 ∉ del ω :=
    fun ℓ => (Finset.mem_sdiff.mp (eKeep ℓ).2).2
  have hdist : ∀ ℓ : Fin Keep.card,
      Function.Injective (fun p : (Bool × Fin D) × Fin s => ω (eKeep ℓ).1 p.1 p.2) := by
    intro ℓ p₁ p₂ heq
    by_contra hne
    apply hkeep_not_del ℓ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨p₁, p₂, hne, heq⟩⟩
  have hlin : ∀ ℓ₁ ℓ₂ : Fin Keep.card, ℓ₁ ≠ ℓ₂ →
      ((Finset.univ.image (fun p : (Bool × Fin D) × Fin s => ω (eKeep ℓ₁).1 p.1 p.2)) ∩
       (Finset.univ.image (fun p : (Bool × Fin D) × Fin s => ω (eKeep ℓ₂).1 p.1 p.2))).card ≤ 1 := by
    intro ℓ₁ ℓ₂ hne
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨p₁, _, hp₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
    obtain ⟨q₁, _, hq₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
    obtain ⟨q₂, _, hq₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
    have htne : (eKeep ℓ₂).1 ≠ (eKeep ℓ₁).1 := fun h =>
      hne (eKeep.injective (Subtype.ext h.symm))
    have hpne : p₁ ≠ p₂ := fun h => hxy (hp₁.symm.trans (by rw [h]; exact hp₂))
    have hqne : q₁ ≠ q₂ := fun h => hxy (hq₁.symm.trans (by rw [h]; exact hq₂))
    apply hkeep_not_del ℓ₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl
      ⟨(eKeep ℓ₂).1, htne, p₁, p₂, q₁, q₂, hpne, hqne, hp₁.trans hq₁.symm, hp₂.trans hq₂.symm⟩)⟩
  have hnotri : ∀ ℓ₁ ℓ₂ ℓ₃ : Fin Keep.card, ℓ₁ ≠ ℓ₂ → ℓ₂ ≠ ℓ₃ → ℓ₁ ≠ ℓ₃ →
      ∀ x y z : Fin g, x ≠ y → y ≠ z → x ≠ z →
      ¬ (x ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => ω (eKeep ℓ₁).1 p.1 p.2) ∧
         y ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => ω (eKeep ℓ₁).1 p.1 p.2) ∧
         y ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => ω (eKeep ℓ₂).1 p.1 p.2) ∧
         z ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => ω (eKeep ℓ₂).1 p.1 p.2) ∧
         z ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => ω (eKeep ℓ₃).1 p.1 p.2) ∧
         x ∈ Finset.univ.image (fun p : (Bool × Fin D) × Fin s => ω (eKeep ℓ₃).1 p.1 p.2)) := by
    rintro ℓ₁ ℓ₂ ℓ₃ h12 h23 h13 x y z hxy hyz hxz ⟨hx1, hy1, hy2, hz2, hz3, hx3⟩
    obtain ⟨p₁, _, hp₁⟩ := Finset.mem_image.mp hx1
    obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp hy1
    obtain ⟨q₁, _, hq₁⟩ := Finset.mem_image.mp hy2
    obtain ⟨q₂, _, hq₂⟩ := Finset.mem_image.mp hz2
    obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hz3
    obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hx3
    have ht12 : (eKeep ℓ₁).1 ≠ (eKeep ℓ₂).1 := fun h => h12 (eKeep.injective (Subtype.ext h))
    have ht23 : (eKeep ℓ₂).1 ≠ (eKeep ℓ₃).1 := fun h => h23 (eKeep.injective (Subtype.ext h))
    have ht13 : (eKeep ℓ₁).1 ≠ (eKeep ℓ₃).1 := fun h => h13 (eKeep.injective (Subtype.ext h))
    have hpne : p₁ ≠ p₂ := fun h => hxy (hp₁.symm.trans (h ▸ hp₂))
    have hqne : q₁ ≠ q₂ := fun h => hyz (hq₁.symm.trans (h ▸ hq₂))
    have hrne : r₁ ≠ r₂ := fun h => hxz (hr₂.symm.trans (h ▸ hr₁))
    apply hkeep_not_del ℓ₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr
      ⟨(eKeep ℓ₂).1, (eKeep ℓ₃).1, ht12, ht23, ht13, p₁, p₂, q₁, q₂, r₁, r₂, hpne, hqne, hrne,
        hp₂.trans hq₁.symm, hq₂.trans hr₁.symm, hr₂.trans hp₁.symm⟩)⟩
  have hdens : ∀ x : Fin g → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
      lam * (g : ℝ) ≤ ∑ j : Fin g, x j →
      K * g ≤ (Finset.univ.filter (fun ℓ : Fin Keep.card =>
        ∀ c : Bool × Fin D, (lam / 2) * (s : ℝ) ≤ ∑ i : Fin s, x (ω (eKeep ℓ).1 c i))).card := by
    intro x hx hsumx
    let v : Fin g → Fin (M + 1) := fun j =>
      ⟨Nat.floor ((M : ℝ) * x j), Nat.lt_succ_of_le (Nat.floor_le_of_le (by
        have : (M : ℝ) * x j ≤ (M : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (hx j).2 (Nat.cast_nonneg M)
        linarith))⟩
    have hv_le : ∀ j : Fin g, xVec v j ≤ x j := fun j => by
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      dsimp only [xVec, v]
      rw [div_le_iff₀ hMR]
      have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hx j).1)
      linarith
    have hv_ge : ∀ j : Fin g, x j - lam / 4 ≤ xVec v j := fun j => by
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hlt : (M : ℝ) * x j < ((Nat.floor ((M : ℝ) * x j) : ℝ) + 1) :=
        Nat.lt_floor_add_one _
      have hdiv : x j < xVec v j + (1 : ℝ) / (M : ℝ) := by
        dsimp only [xVec, v]
        rw [← add_div, lt_div_iff₀ hMR]; linarith
      linarith
    have hsum_v : (3 * lam / 4) * (g : ℝ) ≤ ∑ j : Fin g, xVec v j := by
      have h1 : ∑ j : Fin g, (x j - lam / 4) ≤ ∑ j : Fin g, xVec v j :=
        Finset.sum_le_sum fun j _ => hv_ge j
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    have hfail_lt : (Finset.univ.filter (fun t : Fin T => lineFail v (ω t))).card < K * g := by
      by_contra hge
      push Not at hge
      exact hnot_badVec ⟨v, hsum_v, hge⟩
    let GoodT : Finset (Fin T) :=
      Keep.filter (fun t => ∀ c : Bool × Fin D, (lam / 2) * (s : ℝ) ≤ ∑ i : Fin s, x (ω t c i))
    have hGoodT_card : K * g ≤ GoodT.card := by
      have hcomp : Finset.univ \ GoodT ⊆
          del ω ∪ Finset.univ.filter (fun t : Fin T => lineFail v (ω t)) := by
        intro t ht
        have hnotG : t ∉ GoodT := (Finset.mem_sdiff.mp ht).2
        by_cases hdel : t ∈ del ω
        · exact Finset.mem_union_left _ hdel
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have htK : t ∈ Keep := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdel⟩
          simp only [GoodT, Finset.mem_filter, htK, true_and, not_forall, not_le] at hnotG
          obtain ⟨c, hc⟩ := hnotG
          refine ⟨c, ?_⟩
          have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
          rw [div_lt_iff₀ hsR]
          have hle : ∑ i : Fin s, xVec v (ω t c i) ≤ ∑ i : Fin s, x (ω t c i) :=
            Finset.sum_le_sum fun i _ => hv_le _
          linarith
      have hle := (Finset.card_le_card hcomp).trans (Finset.card_union_le _ _)
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hle
      have hT4 : T = 4 * (K * g) := by dsimp only [T]; ring
      omega
    have hcard_eq : (Finset.univ.filter (fun ℓ : Fin Keep.card =>
          ∀ c : Bool × Fin D, (lam / 2) * (s : ℝ) ≤ ∑ i : Fin s, x (ω (eKeep ℓ).1 c i))).card =
        GoodT.card := by
      rw [← Fintype.card_subtype, ← Fintype.card_coe GoodT]
      let eGood : {ℓ : Fin Keep.card //
            ∀ c : Bool × Fin D, (lam / 2) * (s : ℝ) ≤ ∑ i : Fin s, x (ω (eKeep ℓ).1 c i)} ≃ GoodT := {
        toFun := fun u => ⟨(eKeep u.1).1, Finset.mem_filter.mpr ⟨(eKeep u.1).2, u.2⟩⟩
        invFun := fun y =>
          ⟨eKeep.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩, by
            have h' := (Finset.mem_filter.mp y.2).2
            rwa [show (eKeep (eKeep.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)).1 = y.1 from
              congrArg Subtype.val (eKeep.apply_symm_apply _)]⟩
        left_inv := fun u => Subtype.ext (eKeep.symm_apply_apply u.1)
        right_inv := fun y => Subtype.ext (by
          change (eKeep (eKeep.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)).1 = y.1
          exact congrArg Subtype.val (eKeep.apply_symm_apply _))
      }
      exact Fintype.card_congr eGood
    omega
  exact ⟨{
    L := Keep.card
    line := fun ℓ => ω (eKeep ℓ).1
    distinct_in_line := hdist
    linear := hlin
    no_triangle := hnotri
    density := hdens
  }⟩

/-! ### Section 3: Line-Placed Blowup Graph & Exact Maximal Cliques (Paper Section 16) -/

/-- Theorem 1 input (bipartite linear-transversal family):
there exist `a > 0, b > 0, u₀` such that for all `u ≥ u₀`, there is a bipartite graph `H` on
`Fin u ⊕ Fin u` (with independent parts `Sum.inl` and `Sum.inr`) whose complement satisfies
`AllMaximalCliquesAtLeast Hᶜ (a * u)` and `b * u ≤ Hᶜ.cliqueTransversalNumber`. -/
def BipartiteThm1 : Prop :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ u₀ : ℕ, ∀ u ≥ u₀,
    ∃ H : SimpleGraph (Fin u ⊕ Fin u),
      (∀ x y : Fin u, ¬ H.Adj (Sum.inl x) (Sum.inl y)) ∧
      (∀ x y : Fin u, ¬ H.Adj (Sum.inr x) (Sum.inr y)) ∧
      AllMaximalCliquesAtLeast Hᶜ (a * (u : ℝ)) ∧
      b * (u : ℝ) ≤ (Hᶜ.cliqueTransversalNumber : ℝ)

/-- The set of groups covered by line `ℓ` in a `LineSystem`. -/
def lineEdge {g D s : ℕ} {lam : ℝ} {K : ℕ} (LS : LineSystem g D s lam K)
    (ℓ : Fin LS.L) : Finset (Fin g) :=
  Finset.univ.image (fun p : (Bool × Fin D) × Fin s => LS.line ℓ p.1 p.2)

lemma lineEdge_card {g D s : ℕ} {lam : ℝ} {K : ℕ} (LS : LineSystem g D s lam K)
    (ℓ : Fin LS.L) : (lineEdge LS ℓ).card = 2 * D * s := by
  rw [lineEdge, Finset.card_image_of_injective _ (LS.distinct_in_line ℓ),
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin]

lemma lineEdge_injective {g D s : ℕ} {lam : ℝ} {K : ℕ} (LS : LineSystem g D s lam K)
    (hD : 1 ≤ D) (hs : 1 ≤ s) : Function.Injective (lineEdge LS) := by
  intro ℓ₁ ℓ₂ heq
  by_contra hne
  have hle := LS.linear ℓ₁ ℓ₂ hne
  change (lineEdge LS ℓ₁ ∩ lineEdge LS ℓ₂).card ≤ 1 at hle
  rw [heq, Finset.inter_self, lineEdge_card] at hle
  have h2 : 2 ≤ 2 * D * s := by nlinarith
  omega

/-- The linear, Berge-triangle-free hypergraph of lines from a `LineSystem`. -/
def lineHypergraph {g D s : ℕ} {lam : ℝ} {K : ℕ} (LS : LineSystem g D s lam K)
    (_hD : 1 ≤ D) (_hs : 1 ≤ s) : LinearBergeFreeHypergraph g where
  edges := Finset.univ.image (lineEdge LS)
  linear := fun E₁ hE₁ E₂ hE₂ hne => by
    obtain ⟨ℓ₁, _, rfl⟩ := Finset.mem_image.mp hE₁
    obtain ⟨ℓ₂, _, rfl⟩ := Finset.mem_image.mp hE₂
    exact LS.linear ℓ₁ ℓ₂ (fun h => hne (congrArg _ h))
  no_berge_triangle := fun E₁ hE₁ E₂ hE₂ E₃ hE₃ h12 h23 h13 x y z hxy hyz hxz => by
    obtain ⟨ℓ₁, _, rfl⟩ := Finset.mem_image.mp hE₁
    obtain ⟨ℓ₂, _, rfl⟩ := Finset.mem_image.mp hE₂
    obtain ⟨ℓ₃, _, rfl⟩ := Finset.mem_image.mp hE₃
    exact LS.no_triangle ℓ₁ ℓ₂ ℓ₃ (fun h => h12 (congrArg _ h))
      (fun h => h23 (congrArg _ h)) (fun h => h13 (congrArg _ h)) x y z hxy hyz hxz

/-- Helper equivalence identifying `Fin u ⊕ Fin u` with `Bool × Fin u`. -/
def sumEquivBoolProd (u : ℕ) : (Fin u ⊕ Fin u) ≃ Bool × Fin u where
  toFun := fun x => match x with | Sum.inl a => (false, a) | Sum.inr a => (true, a)
  invFun := fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun p => by cases p with | mk b a => cases b <;> rfl

/-- Placement bijection on a single line `ℓ`: maps vertices of `cliqueBlowup H D`
(on `(Fin (s * m) ⊕ Fin (s * m)) × Fin D`) bijectively onto `{w : Fin g × Fin m // w.1 ∈ lineEdge LS ℓ}`. -/
noncomputable def linePlaceEquiv {g D s m : ℕ} {lam : ℝ} {K : ℕ}
    (LS : LineSystem g D s lam K) (ℓ : Fin LS.L)
    (π : (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m)) :
    ((Fin (s * m) ⊕ Fin (s * m)) × Fin D) ≃ {w : Fin g × Fin m // w.1 ∈ lineEdge LS ℓ} := by
  classical
  let eLine : (Bool × Fin D) × Fin s ≃ {p : Fin g // p ∈ lineEdge LS ℓ} :=
    Equiv.ofBijective
      (fun q => ⟨LS.line ℓ q.1 q.2, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun q₁ q₂ h => LS.distinct_in_line ℓ (congrArg Subtype.val h),
       fun ⟨p, hp⟩ => by
         obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hp
         exact ⟨q, Subtype.ext hq⟩⟩
  let e1 : ((Fin (s * m) ⊕ Fin (s * m)) × Fin D) ≃ (Bool × Fin D) × Fin (s * m) :=
    { toFun := fun v => let ba := sumEquivBoolProd (s * m) v.1; ((ba.1, v.2), ba.2)
      invFun := fun p => ((sumEquivBoolProd (s * m)).symm (p.1.1, p.2), p.1.2)
      left_inv := fun ⟨v, d⟩ => by cases v <;> rfl
      right_inv := fun ⟨⟨b, d⟩, x⟩ => by cases b <;> rfl }
  let e2 : (Bool × Fin D) × Fin (s * m) ≃ ((Bool × Fin D) × Fin s) × Fin m :=
    { toFun := fun p => let ij := π p.1 p.2; ((p.1, ij.1), ij.2)
      invFun := fun q => (q.1.1, (π q.1.1).symm (q.1.2, q.2))
      left_inv := fun ⟨c, x⟩ => by simp
      right_inv := fun ⟨⟨c, i⟩, j⟩ => by simp }
  let e3 : ((Bool × Fin D) × Fin s) × Fin m ≃ {w : Fin g × Fin m // w.1 ∈ lineEdge LS ℓ} :=
    { toFun := fun q => ⟨((eLine q.1).1, q.2), (eLine q.1).2⟩
      invFun := fun w => (eLine.symm ⟨w.1.1, w.2⟩, w.1.2)
      left_inv := fun ⟨q, j⟩ => by simp
      right_inv := fun ⟨⟨p, j⟩, hp⟩ => by
        apply Subtype.ext
        exact Prod.ext (congrArg Subtype.val (eLine.apply_symm_apply ⟨p, hp⟩)) rfl }
  exact (e1.trans e2).trans e3

lemma linePlaceEquiv_apply_inl {g D s m : ℕ} {lam : ℝ} {K : ℕ}
    (LS : LineSystem g D s lam K) (ℓ : Fin LS.L)
    (π : (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m))
    (x : Fin (s * m)) (d : Fin D) :
    (linePlaceEquiv LS ℓ π (Sum.inl x, d)).1 =
      (LS.line ℓ (false, d) (π (false, d) x).1, (π (false, d) x).2) := rfl

lemma linePlaceEquiv_apply_inr {g D s m : ℕ} {lam : ℝ} {K : ℕ}
    (LS : LineSystem g D s lam K) (ℓ : Fin LS.L)
    (π : (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m))
    (x : Fin (s * m)) (d : Fin D) :
    (linePlaceEquiv LS ℓ π (Sum.inr x, d)).1 =
      (LS.line ℓ (true, d) (π (true, d) x).1, (π (true, d) x).2) := rfl

lemma linePlaceEquiv_fst_eq_iff {g D s m : ℕ} {lam : ℝ} {K : ℕ}
    (LS : LineSystem g D s lam K) (ℓ : Fin LS.L)
    (π : (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m))
    {v₁ v₂ : (Fin (s * m) ⊕ Fin (s * m)) × Fin D}
    (heq : (linePlaceEquiv LS ℓ π v₁).1.1 = (linePlaceEquiv LS ℓ π v₂).1.1) :
    v₁.2 = v₂.2 ∧ (sumEquivBoolProd (s * m) v₁.1).1 = (sumEquivBoolProd (s * m) v₂.1).1 := by
  rcases v₁ with ⟨x₁, d₁⟩; rcases v₂ with ⟨x₂, d₂⟩
  cases x₁ <;> cases x₂ <;>
    simp only [linePlaceEquiv_apply_inl, linePlaceEquiv_apply_inr, sumEquivBoolProd] at heq ⊢
  · have h := @LS.distinct_in_line ℓ ((false, d₁), _) ((false, d₂), _) heq
    exact ⟨congrArg (fun p => p.1.2) h, rfl⟩
  · have h := @LS.distinct_in_line ℓ ((false, d₁), _) ((true, d₂), _) heq
    have hb : false = true := congrArg (fun p => p.1.1) h
    cases hb
  · have h := @LS.distinct_in_line ℓ ((true, d₁), _) ((false, d₂), _) heq
    have hb : true = false := congrArg (fun p => p.1.1) h
    cases hb
  · have h := @LS.distinct_in_line ℓ ((true, d₁), _) ((true, d₂), _) heq
    exact ⟨congrArg (fun p => p.1.2) h, rfl⟩

/-- Local fibre family placing `cliqueBlowup H D` on each line of `LS` via `π`. -/
noncomputable def lineLocalFamily {g D s m : ℕ} {lam : ℝ} {K : ℕ}
    (LS : LineSystem g D s lam K) (hD : 1 ≤ D) (hs : 1 ≤ s)
    (H : SimpleGraph (Fin (s * m) ⊕ Fin (s * m)))
    (hbl : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inl x) (Sum.inl y))
    (hbr : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inr x) (Sum.inr y))
    (π : Fin LS.L → (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m)) :
    LocalFibreFamily (lineHypergraph LS hD hs) m where
  adj := fun E u v =>
    ∃ ℓ : Fin LS.L, lineEdge LS ℓ = E ∧
      ∃ hu : u.1 ∈ lineEdge LS ℓ, ∃ hv : v.1 ∈ lineEdge LS ℓ,
        (cliqueBlowup H D).Adj
          ((linePlaceEquiv LS ℓ (π ℓ)).symm ⟨u, hu⟩)
          ((linePlaceEquiv LS ℓ (π ℓ)).symm ⟨v, hv⟩)
  symm := fun _ _ _ ⟨ℓ, hE, hu, hv, hadj⟩ => ⟨ℓ, hE, hv, hu, hadj.symm⟩
  irrefl := fun _ _ ⟨_, _, _, _, hadj⟩ => (cliqueBlowup H D).loopless.irrefl _ hadj
  fibre_indep := fun _ p i j ⟨ℓ, _, hu, hv, hadj⟩ => by
    have hfst : (linePlaceEquiv LS ℓ (π ℓ) ((linePlaceEquiv LS ℓ (π ℓ)).symm ⟨(p, i), hu⟩)).1.1 =
        (linePlaceEquiv LS ℓ (π ℓ) ((linePlaceEquiv LS ℓ (π ℓ)).symm ⟨(p, j), hv⟩)).1.1 := by
      simp
    obtain ⟨hd, hb⟩ := linePlaceEquiv_fst_eq_iff LS ℓ (π ℓ) hfst
    generalize hv₁ : (linePlaceEquiv LS ℓ (π ℓ)).symm ⟨(p, i), hu⟩ = v₁ at hd hb hadj
    generalize hv₂ : (linePlaceEquiv LS ℓ (π ℓ)).symm ⟨(p, j), hv⟩ = v₂ at hd hb hadj
    rcases hadj with ⟨_, hne⟩ | hH
    · exact hne hd
    · rcases v₁ with ⟨x₁, d₁⟩; rcases v₂ with ⟨x₂, d₂⟩
      cases x₁ <;> cases x₂ <;> simp [sumEquivBoolProd] at hb
      · exact hbl _ _ hH
      · exact hbr _ _ hH

lemma lineLocalFamily_adj_iff {g D s m : ℕ} {lam : ℝ} {K : ℕ}
    (LS : LineSystem g D s lam K) (hD : 1 ≤ D) (hs : 1 ≤ s)
    (H : SimpleGraph (Fin (s * m) ⊕ Fin (s * m)))
    (hbl : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inl x) (Sum.inl y))
    (hbr : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inr x) (Sum.inr y))
    (π : Fin LS.L → (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m))
    (ℓ : Fin LS.L) {u v : Fin g × Fin m}
    (hu : u.1 ∈ lineEdge LS ℓ) (hv : v.1 ∈ lineEdge LS ℓ) :
    (lineLocalFamily LS hD hs H hbl hbr π).adj (lineEdge LS ℓ) u v ↔
      (cliqueBlowup H D).Adj
        ((linePlaceEquiv LS ℓ (π ℓ)).symm ⟨u, hu⟩)
        ((linePlaceEquiv LS ℓ (π ℓ)).symm ⟨v, hv⟩) := by
  constructor
  · rintro ⟨ℓ', hEq, hu', hv', hadj⟩
    have hℓ : ℓ' = ℓ := lineEdge_injective LS hD hs hEq
    subst hℓ
    exact hadj
  · intro hadj
    exact ⟨ℓ, rfl, hu, hv, hadj⟩

/-- Every local maximal independent set on `lineEdge LS ℓ` pulls back to a maximal independent
set of `cliqueBlowup H D` of the exact same cardinality. -/
lemma lineLocal_maxIndep_card_ge {g D s m : ℕ} {lam : ℝ} {K : ℕ}
    (LS : LineSystem g D s lam K) (hD : 1 ≤ D) (hs : 1 ≤ s)
    (H : SimpleGraph (Fin (s * m) ⊕ Fin (s * m)))
    (hbl : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inl x) (Sum.inl y))
    (hbr : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inr x) (Sum.inr y))
    (π : Fin LS.L → (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m))
    {k : ℝ} (hHmin : AllMaximalCliquesAtLeast Hᶜ k)
    (ℓ : Fin LS.L) {S : Finset (Fin g × Fin m)}
    (hSE : ∀ w ∈ S, w.1 ∈ lineEdge LS ℓ)
    (hSloc : Maximal (fun t : Finset (Fin g × Fin m) =>
      (∀ w ∈ t, w.1 ∈ lineEdge LS ℓ) ∧
      (localEdgeGraph (lineLocalFamily LS hD hs H hbl hbr π) (lineEdge LS ℓ)).IsIndepSet (t : Set _)) S) :
    k ≤ (S.card : ℝ) := by
  classical
  let e := linePlaceEquiv LS ℓ (π ℓ)
  let S₀ : Finset ((Fin (s * m) ⊕ Fin (s * m)) × Fin D) :=
    Finset.univ.filter (fun v => (e v).1 ∈ S)
  have hS₀_card : S₀.card = S.card := by
    have himg : S₀.image (fun v => (e v).1) = S := by
      ext w
      simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hw
        exact ⟨e.symm ⟨w, hSE w hw⟩, by simp [e.apply_symm_apply, hw], by simp [e.apply_symm_apply]⟩
    rw [← himg, Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
  have hS₀_max : Maximal (fun t : Finset ((Fin (s * m) ⊕ Fin (s * m)) × Fin D) =>
      (cliqueBlowup H D).IsIndepSet (t : Set _)) S₀ := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab hadj
      have haS : (e a).1 ∈ S := (Finset.mem_filter.mp ha).2
      have hbS : (e b).1 ∈ S := (Finset.mem_filter.mp hb).2
      have hne : (e a).1 ≠ (e b).1 := fun h => hab (e.injective (Subtype.ext h))
      have hloc := (lineLocalFamily_adj_iff LS hD hs H hbl hbr π ℓ (e a).2 (e b).2).mpr (by simpa [e] using hadj)
      exact hSloc.1.2 haS hbS hne ⟨(e a).2, (e b).2, hloc⟩
    · intro t ht hSt v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let t' : Finset (Fin g × Fin m) := t.image (fun x => (e x).1)
      have ht'E : ∀ w ∈ t', w.1 ∈ lineEdge LS ℓ := by
        intro w hw; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw; exact (e x).2
      have ht'Ind : (localEdgeGraph (lineLocalFamily LS hD hs H hbl hbr π) (lineEdge LS ℓ)).IsIndepSet (t' : Set _) := by
        intro a ha b hb hab hadj
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        have hxy : x ≠ y := fun h => hab (by rw [h])
        have hcb := (lineLocalFamily_adj_iff LS hD hs H hbl hbr π ℓ (e x).2 (e y).2).mp hadj.2.2
        exact ht hx hy hxy (by simpa [e] using hcb)
      have hSt' : S ⊆ t' := by
        intro w hw
        have hmem : e.symm ⟨w, hSE w hw⟩ ∈ S₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e.apply_symm_apply, hw]⟩
        exact Finset.mem_image.mpr ⟨e.symm ⟨w, hSE w hw⟩, hSt hmem, by simp [e.apply_symm_apply]⟩
      exact hSloc.2 ⟨ht'E, ht'Ind⟩ hSt' (Finset.mem_image_of_mem _ hv)
  obtain ⟨hproj, hcard_eq⟩ := cliqueBlowup_maxIndep_proj hD hS₀_max
  have hge := hHmin (S₀.image Prod.fst).card
    ⟨S₀.image Prod.fst, (maximal_clique_compl_iff H _).mpr hproj, rfl⟩
  rw [← hS₀_card, hcard_eq]
  exact hge

/-- Lifting a maximal independent set of `cliqueBlowup H D` inside `W` on line `ℓ` to a local
maximal independent set on `lineEdge LS ℓ` with `≥ 2` fibres (whenever `m < a * (s * m)`). -/
lemma lineLocal_hit_of_unmissed {g D s m : ℕ} {lam : ℝ} {K : ℕ}
    (LS : LineSystem g D s lam K) (hD : 1 ≤ D) (hs : 1 ≤ s)
    (H : SimpleGraph (Fin (s * m) ⊕ Fin (s * m)))
    (hbl : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inl x) (Sum.inl y))
    (hbr : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inr x) (Sum.inr y))
    (π : Fin LS.L → (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m))
    {a : ℝ} (hHmin : AllMaximalCliquesAtLeast Hᶜ (a * ((s * m : ℕ) : ℝ)))
    (hma : (m : ℝ) < a * ((s * m : ℕ) : ℝ))
    (W : Finset (Fin g × Fin m)) (ℓ : Fin LS.L)
    (hmiss : (Finset.univ.filter (fun v : Fin (s * m) ⊕ Fin (s * m) =>
        ∀ d : Fin D, (linePlaceEquiv LS ℓ (π ℓ) (v, d)).1 ∉ W)).card <
      Hᶜ.cliqueTransversalNumber) :
    ∃ S : Finset (Fin g × Fin m),
      S ⊆ W ∧ (∀ w ∈ S, w.1 ∈ lineEdge LS ℓ) ∧
      Maximal (fun t : Finset (Fin g × Fin m) =>
        (∀ w ∈ t, w.1 ∈ lineEdge LS ℓ) ∧
        (localEdgeGraph (lineLocalFamily LS hD hs H hbl hbr π) (lineEdge LS ℓ)).IsIndepSet (t : Set _)) S ∧
      (∃ u ∈ S, ∃ v ∈ S, u.1 ≠ v.1) := by
  classical
  let e := linePlaceEquiv LS ℓ (π ℓ)
  let W₀ : Finset ((Fin (s * m) ⊕ Fin (s * m)) × Fin D) :=
    Finset.univ.filter (fun vd => (e vd).1 ∈ W)
  have hmiss' : (Finset.univ.filter (fun v : Fin (s * m) ⊕ Fin (s * m) =>
      ∀ d : Fin D, (v, d) ∉ W₀)).card < Hᶜ.cliqueTransversalNumber := by
    convert hmiss using 2
    ext v; simp [W₀, e]
  obtain ⟨S₀, hS₀W, hS₀big⟩ := cliqueBlowup_hitting_of_unmissed hmiss'
  have hS₀I := (maximal_clique_compl_iff (cliqueBlowup H D) S₀).mp hS₀big.1
  let S : Finset (Fin g × Fin m) := S₀.image (fun x => (e x).1)
  have hSW : S ⊆ W := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp (hS₀W hx)).2
  have hSE : ∀ w ∈ S, w.1 ∈ lineEdge LS ℓ := by
    intro w hw; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw; exact (e x).2
  have hSloc : Maximal (fun t : Finset (Fin g × Fin m) =>
      (∀ w ∈ t, w.1 ∈ lineEdge LS ℓ) ∧
      (localEdgeGraph (lineLocalFamily LS hD hs H hbl hbr π) (lineEdge LS ℓ)).IsIndepSet (t : Set _)) S := by
    refine ⟨⟨hSE, ?_⟩, ?_⟩
    · intro a ha b hb hab hadj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hcb := (lineLocalFamily_adj_iff LS hD hs H hbl hbr π ℓ (e x).2 (e y).2).mp hadj.2.2
      exact hS₀I.1 hx hy hxy (by simpa [e] using hcb)
    · intro t ⟨htE, htInd⟩ hSt w hw
      let t₀ : Finset ((Fin (s * m) ⊕ Fin (s * m)) × Fin D) :=
        Finset.univ.filter (fun x => (e x).1 ∈ t)
      have ht₀Ind : (cliqueBlowup H D).IsIndepSet (t₀ : Set _) := by
        intro x hx y hy hxy hadj
        have hx' : (e x).1 ∈ t := (Finset.mem_filter.mp hx).2
        have hy' : (e y).1 ∈ t := (Finset.mem_filter.mp hy).2
        have hne : (e x).1 ≠ (e y).1 := fun h => hxy (e.injective (Subtype.ext h))
        have hloc := (lineLocalFamily_adj_iff LS hD hs H hbl hbr π ℓ (e x).2 (e y).2).mpr (by simpa [e] using hadj)
        exact htInd hx' hy' hne ⟨(e x).2, (e y).2, hloc⟩
      have hS₀t₀ : S₀ ⊆ t₀ := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSt (Finset.mem_image_of_mem _ hx)⟩
      have hmem : e.symm ⟨w, htE w hw⟩ ∈ S₀ :=
        hS₀I.2 ht₀Ind hS₀t₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e.apply_symm_apply, hw]⟩)
      exact Finset.mem_image.mpr ⟨e.symm ⟨w, htE w hw⟩, hmem, by simp [e.apply_symm_apply]⟩
  have hS_gt_m : (m : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le hma (lineLocal_maxIndep_card_ge LS hD hs H hbl hbr π hHmin ℓ hSE hSloc)
  have hS_gt_m_nat : m < S.card := by exact_mod_cast hS_gt_m
  have htwo : ∃ u ∈ S, ∃ v ∈ S, u.1 ≠ v.1 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hsub : S ⊆ (Finset.univ : Finset (Fin m)).image (fun j => (u₀.1, j)) := by
      intro w hw
      have h1 : w.1 = u₀.1 := (hnone u₀ hu₀ w hw).symm
      exact Finset.mem_image.mpr ⟨w.2, Finset.mem_univ _, Prod.ext h1.symm rfl⟩
    have hle := Finset.card_le_card hsub
    have himg_card : ((Finset.univ : Finset (Fin m)).image (fun j => (u₀.1, j))).card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
          Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨S, hSW, hSE, hSloc, htwo⟩

/-- Paper Section 16 Summary Theorem:
Given `LS : LineSystem g D s lam K`, bipartite `H` on `Fin (s*m) ⊕ Fin (s*m)` with
`AllMaximalCliquesAtLeast Hᶜ (a * (s * m))` and `m < a * (s * m)`, and any placement `π`,
the assembled graph `G = (assembledGraph (lineHypergraph LS) (lineLocalFamily ...))ᶜ`
satisfies `AllMaximalCliquesAtLeast G m`, and if every `W` of size `≥ k` has some line `ℓ`
with `< τ(Hᶜ)` missed vertices, then `g * m + 1 - k ≤ G.cliqueTransversalNumber`. -/
theorem lineBlowup_properties {g D s m k : ℕ} {lam : ℝ} {K : ℕ}
    (hg : 0 < g) (hD : 1 ≤ D) (hs : 1 ≤ s)
    (LS : LineSystem g D s lam K)
    (H : SimpleGraph (Fin (s * m) ⊕ Fin (s * m)))
    (hbl : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inl x) (Sum.inl y))
    (hbr : ∀ x y : Fin (s * m), ¬ H.Adj (Sum.inr x) (Sum.inr y))
    (π : Fin LS.L → (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m))
    {a : ℝ} (hHmin : AllMaximalCliquesAtLeast Hᶜ (a * ((s * m : ℕ) : ℝ)))
    (hma : (m : ℝ) < a * ((s * m : ℕ) : ℝ))
    (hgood : ∀ W : Finset (Fin g × Fin m), k ≤ W.card →
      ∃ ℓ : Fin LS.L,
        (Finset.univ.filter (fun v : Fin (s * m) ⊕ Fin (s * m) =>
          ∀ d : Fin D, (linePlaceEquiv LS ℓ (π ℓ) (v, d)).1 ∉ W)).card <
        Hᶜ.cliqueTransversalNumber) :
    let G := (assembledGraph (lineHypergraph LS hD hs) (lineLocalFamily LS hD hs H hbl hbr π))ᶜ
    AllMaximalCliquesAtLeast G (m : ℝ) ∧ g * m + 1 - k ≤ G.cliqueTransversalNumber := by
  intro G
  refine ⟨?_, ?_⟩
  · intro sz ⟨S, hSmax, hScard⟩
    rw [maximal_clique_compl_iff] at hSmax
    have hm_le : m ≤ S.card := by
      apply assembledGraph_maxIndep_card_ge hg le_rfl (lineHypergraph LS hD hs)
        (lineLocalFamily LS hD hs H hbl hbr π)
      · intro E hE S' hS'E hS'loc
        obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hE
        have hge := lineLocal_maxIndep_card_ge LS hD hs H hbl hbr π hHmin ℓ hS'E hS'loc
        have hlt : (m : ℝ) < (S'.card : ℝ) := lt_of_lt_of_le hma hge
        exact le_of_lt (by exact_mod_cast hlt)
      · exact hSmax
    rw [← hScard]
    exact_mod_cast hm_le
  · apply amplification_transversal_ge_of_hitting (lineHypergraph LS hD hs)
      (lineLocalFamily LS hD hs H hbl hbr π)
    intro W hWk
    obtain ⟨ℓ, hmiss⟩ := hgood W hWk
    obtain ⟨S, hSW, hSE, hSloc, htwo⟩ :=
      lineLocal_hit_of_unmissed LS hD hs H hbl hbr π hHmin hma W ℓ hmiss
    exact ⟨lineEdge LS ℓ, Finset.mem_image_of_mem _ (Finset.mem_univ ℓ), S, hSW, hSE, hSloc, htwo⟩

/-! ### Section 4: Sampling-Without-Replacement Union Bound, Padding & Theorem 2 (Paper Section 17) -/

/-- Product-space cardinality bound for a dependent family of predicates `P : Fin L → α → Prop`
over a subset `I ⊆ Fin L` of coordinates, each having at most `|α| * r` bad outcomes. -/
lemma card_pi_forall_le {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : Fin L → α → Prop) [∀ ℓ, DecidablePred (P ℓ)] (I : Finset (Fin L))
    {r : ℝ} (_hr : 0 ≤ r)
    (hP : ∀ ℓ ∈ I, (Fintype.card {a : α // P ℓ a} : ℝ) ≤ (Fintype.card α : ℝ) * r) :
    (Fintype.card {ω : Fin L → α // ∀ ℓ ∈ I, P ℓ (ω ℓ)} : ℝ) ≤
      (Fintype.card (Fin L → α) : ℝ) * r ^ I.card := by
  classical
  let e : {ω : Fin L → α // ∀ ℓ ∈ I, P ℓ (ω ℓ)} ≃ ((ℓ : Fin L) → {a : α // ℓ ∈ I → P ℓ a}) := {
    toFun := fun ⟨ω, hω⟩ ℓ => ⟨ω ℓ, fun hℓ => hω ℓ hℓ⟩
    invFun := fun f => ⟨fun ℓ => (f ℓ).1, fun ℓ hℓ => (f ℓ).2 hℓ⟩
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun _ => rfl
  }
  rw [Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod]
  have hterm : ∀ ℓ : Fin L,
      (Fintype.card {a : α // ℓ ∈ I → P ℓ a} : ℝ) ≤
        (Fintype.card α : ℝ) * (if ℓ ∈ I then r else 1) := by
    intro ℓ
    split_ifs with hℓ
    · have hEq : Fintype.card {a : α // ℓ ∈ I → P ℓ a} = Fintype.card {a : α // P ℓ a} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun a => ⟨fun h => h hℓ, fun h _ => h⟩)
      rw [hEq]
      exact hP ℓ hℓ
    · rw [mul_one]
      have hEq : Fintype.card {a : α // ℓ ∈ I → P ℓ a} = Fintype.card α :=
        Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun a => ⟨a, fun h => (hℓ h).elim⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hEq]
  calc ∏ ℓ : Fin L, (Fintype.card {a : α // ℓ ∈ I → P ℓ a} : ℝ)
      ≤ ∏ ℓ : Fin L, ((Fintype.card α : ℝ) * (if ℓ ∈ I then r else 1)) := by
        gcongr with ℓ _; exact hterm ℓ
    _ = (∏ _ℓ : Fin L, (Fintype.card α : ℝ)) * (∏ ℓ : Fin L, if ℓ ∈ I then r else 1) :=
        Finset.prod_mul_distrib
    _ = (Fintype.card (Fin L → α) : ℝ) * r ^ I.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_ite,
            Finset.prod_const, Finset.prod_const_one, mul_one]
        have hfilt : (Finset.univ.filter (fun ℓ : Fin L => ℓ ∈ I)) = I := by ext ℓ; simp
        rw [hfilt, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Single-line sampling-without-replacement bound for a fixed subset `A ⊆ Fin (s*m) ⊕ Fin (s*m)`:
if every class `c : Bool × Fin D` on line `ℓ` has `W`-density at least `p`, then at most an
`exp(-p * D * |A|)` fraction of placements `π : (Bool × Fin D) → (Fin (s*m) ≃ Fin s × Fin m)`
miss all vertices of `A`. -/
lemma card_linePlace_avoid_set_le {g D s m : ℕ} {lam : ℝ} {K : ℕ}
    (hs : 0 < s) (hm : 0 < m)
    (LS : LineSystem g D s lam K) (ℓ : Fin LS.L)
    (W : Finset (Fin g × Fin m)) {p : ℝ}
    (hdens : ∀ c : Bool × Fin D,
      p * ((s * m : ℕ) : ℝ) ≤
        ((Finset.univ : Finset (Fin s × Fin m)).filter (fun ij => (LS.line ℓ c ij.1, ij.2) ∈ W)).card)
    (A : Finset (Fin (s * m) ⊕ Fin (s * m))) :
    let OnePlace := (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m)
    (Fintype.card {π : OnePlace //
        ∀ v ∈ A, ∀ d : Fin D, (linePlaceEquiv LS ℓ π (v, d)).1 ∉ W} : ℝ) ≤
      (Fintype.card OnePlace : ℝ) * Real.exp (-p * (D : ℝ) * (A.card : ℝ)) := by
  classical
  intro OnePlace
  let A_f : Finset (Fin (s * m)) := Finset.univ.filter (fun x => Sum.inl x ∈ A)
  let A_t : Finset (Fin (s * m)) := Finset.univ.filter (fun x => Sum.inr x ∈ A)
  have hA_split : A_f.card + A_t.card = A.card := by
    have hdisj : Disjoint (A_f.image Sum.inl) (A_t.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
      cases h
    have hunion : (A_f.image Sum.inl) ∪ (A_t.image Sum.inr) = A := by
      ext v; cases v with
      | inl x => simp [A_f]
      | inr x => simp [A_t]
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
  let Ac (c : Bool × Fin D) : Finset (Fin (s * m)) := if c.1 then A_t else A_f
  let Bc (c : Bool × Fin D) : Finset (Fin s × Fin m) :=
    Finset.univ.filter (fun ij => (LS.line ℓ c ij.1, ij.2) ∈ W)
  let e : {π : OnePlace // ∀ v ∈ A, ∀ d : Fin D, (linePlaceEquiv LS ℓ π (v, d)).1 ∉ W} ≃
      ((c : Bool × Fin D) → {e : Fin (s * m) ≃ Fin s × Fin m // ∀ x ∈ Ac c, e x ∉ Bc c}) := {
    toFun := fun ⟨π, hπ⟩ c =>
      ⟨π c, fun x hx hmem => by
        rcases c with ⟨b, d⟩
        cases b
        · simp only [Ac, Bool.false_eq_true, ↓reduceIte, A_f, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hW : (LS.line ℓ (false, d) (π (false, d) x).1, (π (false, d) x).2) ∈ W :=
            (Finset.mem_filter.mp hmem).2
          exact hπ (Sum.inl x) hx d hW
        · simp only [Ac, ↓reduceIte, A_t, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hW : (LS.line ℓ (true, d) (π (true, d) x).1, (π (true, d) x).2) ∈ W :=
            (Finset.mem_filter.mp hmem).2
          exact hπ (Sum.inr x) hx d hW⟩
    invFun := fun f =>
      ⟨fun c => (f c).1, fun v hv d hW => by
        cases v with
        | inl x =>
          have hx : x ∈ Ac (false, d) := by simp [Ac, A_f, hv]
          exact (f (false, d)).2 x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩)
        | inr x =>
          have hx : x ∈ Ac (true, d) := by simp [Ac, A_t, hv]
          exact (f (true, d)).2 x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩)⟩
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun _ => rfl
  }
  rw [Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod]
  have hcard_sm : s * m = Fintype.card (Fin s × Fin m) := by simp
  have hsm_pos : 0 < s * m := Nat.mul_pos hs hm
  have hOnePlace : (Fintype.card OnePlace : ℝ) =
      ∏ _c : Bool × Fin D, (Nat.factorial (s * m) : ℝ) := by
    have hfac : Fintype.card (Fin (s * m) ≃ Fin s × Fin m) = Nat.factorial (s * m) := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp : Fintype.card (Fin (s * m)) = Fintype.card (Fin s × Fin m))),
          Fintype.card_fin]
    simp only [OnePlace, Fintype.card_fun, hfac, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  have hsum_Ac : ∑ c : Bool × Fin D, (-p * ((Ac c).card : ℝ)) = -p * (D : ℝ) * (A.card : ℝ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Ac, ↓reduceIte, Bool.false_eq_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hA_R : (A_f.card : ℝ) + (A_t.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hA_split
    rw [← hA_R]; ring
  calc ∏ c : Bool × Fin D, (Fintype.card {e : Fin (s * m) ≃ Fin s × Fin m // ∀ x ∈ Ac c, e x ∉ Bc c} : ℝ)
      ≤ ∏ c : Bool × Fin D, ((Nat.factorial (s * m) : ℝ) * Real.exp (-p * ((Ac c).card : ℝ))) := by
        gcongr with c _; exact card_equiv_avoid_le hsm_pos hcard_sm (Ac c) (Bc c) (hdens c)
    _ = (∏ _c : Bool × Fin D, (Nat.factorial (s * m) : ℝ)) *
          (∏ c : Bool × Fin D, Real.exp (-p * ((Ac c).card : ℝ))) := Finset.prod_mul_distrib
    _ = (Fintype.card OnePlace : ℝ) * Real.exp (∑ c : Bool × Fin D, (-p * ((Ac c).card : ℝ))) := by
        rw [hOnePlace, Real.exp_sum]
    _ = (Fintype.card OnePlace : ℝ) * Real.exp (-p * (D : ℝ) * (A.card : ℝ)) := by rw [hsum_Ac]

/-- Single-line union bound over all `t`-element subsets `A ⊆ Fin (s*m) ⊕ Fin (s*m)`:
if every class on line `ℓ` has `W`-density `≥ p`, then the number of placements `π` with `≥ t`
missed vertices is at most `|OnePlace| * 4^(s*m) * exp(-p * D * t)`. -/
lemma card_linePlace_many_missed_le {g D s m t : ℕ} {lam : ℝ} {K : ℕ}
    (hs : 0 < s) (hm : 0 < m)
    (LS : LineSystem g D s lam K) (ℓ : Fin LS.L)
    (W : Finset (Fin g × Fin m)) {p : ℝ}
    (hdens : ∀ c : Bool × Fin D,
      p * ((s * m : ℕ) : ℝ) ≤
        ((Finset.univ : Finset (Fin s × Fin m)).filter (fun ij => (LS.line ℓ c ij.1, ij.2) ∈ W)).card) :
    let OnePlace := (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m)
    (Fintype.card {π : OnePlace //
        t ≤ (Finset.univ.filter (fun v : Fin (s * m) ⊕ Fin (s * m) =>
          ∀ d : Fin D, (linePlaceEquiv LS ℓ π (v, d)).1 ∉ W)).card} : ℝ) ≤
      (Fintype.card OnePlace : ℝ) * ((4 : ℝ) ^ (s * m) * Real.exp (-p * (D : ℝ) * (t : ℝ))) := by
  classical
  intro OnePlace
  let PowT : Finset (Finset (Fin (s * m) ⊕ Fin (s * m))) :=
    (Finset.univ : Finset (Fin (s * m) ⊕ Fin (s * m))).powerset.filter (fun A => A.card = t)
  have hsub : Finset.univ.filter (fun π : OnePlace =>
        t ≤ (Finset.univ.filter (fun v : Fin (s * m) ⊕ Fin (s * m) =>
          ∀ d : Fin D, (linePlaceEquiv LS ℓ π (v, d)).1 ∉ W)).card) ⊆
      PowT.biUnion (fun A => Finset.univ.filter (fun π : OnePlace =>
        ∀ v ∈ A, ∀ d : Fin D, (linePlaceEquiv LS ℓ π (v, d)).1 ∉ W)) := by
    intro π hπ
    have hcnt := (Finset.mem_filter.mp hπ).2
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcnt
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hAcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => (Finset.mem_filter.mp (hAsub hv)).2⟩⟩
  have hPow_le : (PowT.card : ℝ) ≤ (4 : ℝ) ^ (s * m) := by
    have h1 : PowT.card ≤ ((Finset.univ : Finset (Fin (s * m) ⊕ Fin (s * m))).powerset).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h1
    have h4 : (2 : ℕ) ^ (s * m + s * m) = 4 ^ (s * m) := by
      rw [show s * m + s * m = 2 * (s * m) by ring, pow_mul]; norm_num
    rw [h4] at h1
    exact_mod_cast h1
  rw [Fintype.card_subtype]
  calc ((Finset.univ.filter (fun π : OnePlace =>
          t ≤ (Finset.univ.filter (fun v : Fin (s * m) ⊕ Fin (s * m) =>
            ∀ d : Fin D, (linePlaceEquiv LS ℓ π (v, d)).1 ∉ W)).card)).card : ℝ)
      ≤ ((PowT.biUnion (fun A => Finset.univ.filter (fun π : OnePlace =>
          ∀ v ∈ A, ∀ d : Fin D, (linePlaceEquiv LS ℓ π (v, d)).1 ∉ W))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ A ∈ PowT, ((Finset.univ.filter (fun π : OnePlace =>
          ∀ v ∈ A, ∀ d : Fin D, (linePlaceEquiv LS ℓ π (v, d)).1 ∉ W)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ PowT, (Fintype.card OnePlace : ℝ) * Real.exp (-p * (D : ℝ) * (t : ℝ)) := by
        apply Finset.sum_le_sum; intro A hA
        have hAc : A.card = t := (Finset.mem_filter.mp hA).2
        rw [← Fintype.card_subtype, ← hAc]
        exact card_linePlace_avoid_set_le hs hm LS ℓ W hdens A
    _ = (PowT.card : ℝ) * ((Fintype.card OnePlace : ℝ) * Real.exp (-p * (D : ℝ) * (t : ℝ))) := by simp
    _ ≤ (4 : ℝ) ^ (s * m) * ((Fintype.card OnePlace : ℝ) * Real.exp (-p * (D : ℝ) * (t : ℝ))) :=
        mul_le_mul_of_nonneg_right hPow_le (by positivity)
    _ = (Fintype.card OnePlace : ℝ) * ((4 : ℝ) ^ (s * m) * Real.exp (-p * (D : ℝ) * (t : ℝ))) := by ring

/-- Paper Section 17 Core Probabilistic Existence:
Given `LS : LineSystem g D s lam 2` and `t` satisfying the per-line exponential bound
`4^(s*m) * exp(-(lam/2) * D * t) ≤ exp(-2 * s * m)`, there exists a placement
`π : Fin LS.L → (Bool × Fin D) → (Fin (s*m) ≃ Fin s × Fin m)` such that every `W ⊆ Fin g × Fin m`
of size `≥ lam * (g * m)` has a line `ℓ` with strictly fewer than `t` missed vertices. -/
theorem exists_good_placement {g D s m t : ℕ} {lam : ℝ}
    (hg : 0 < g) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (LS : LineSystem g D s lam 2)
    (hexp : (4 : ℝ) ^ (s * m) * Real.exp (-(lam / 2) * (D : ℝ) * (t : ℝ)) ≤
      Real.exp (-2 * ((s * m : ℕ) : ℝ))) :
    ∃ π : Fin LS.L → (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m),
      ∀ W : Finset (Fin g × Fin m), lam * ((g * m : ℕ) : ℝ) ≤ (W.card : ℝ) →
        ∃ ℓ : Fin LS.L,
          (Finset.univ.filter (fun v : Fin (s * m) ⊕ Fin (s * m) =>
            ∀ d : Fin D, (linePlaceEquiv LS ℓ (π ℓ) (v, d)).1 ∉ W)).card < t := by
  classical
  let OnePlace := (Bool × Fin D) → (Fin (s * m) ≃ Fin s × Fin m)
  let Ω := Fin LS.L → OnePlace
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have h1 : 0 < Fintype.card (Fin (s * m) ≃ Fin s × Fin m) := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp : Fintype.card (Fin (s * m)) = Fintype.card (Fin s × Fin m))),
          Fintype.card_fin]
      exact Nat.factorial_pos _
    have h2 : 0 < Fintype.card Ω := by
      simp only [Ω, OnePlace, Fintype.card_fun]
      exact Nat.pow_pos (Nat.pow_pos h1)
    exact_mod_cast h2
  let LargeW : Finset (Finset (Fin g × Fin m)) :=
    Finset.univ.filter (fun W => lam * ((g * m : ℕ) : ℝ) ≤ (W.card : ℝ))
  let failLine (W : Finset (Fin g × Fin m)) (ℓ : Fin LS.L) (π₀ : OnePlace) : Prop :=
    t ≤ (Finset.univ.filter (fun v : Fin (s * m) ⊕ Fin (s * m) =>
      ∀ d : Fin D, (linePlaceEquiv LS ℓ π₀ (v, d)).1 ∉ W)).card
  have hperW : ∀ W ∈ LargeW,
      ((Finset.univ.filter (fun π : Ω => ∀ ℓ : Fin LS.L, failLine W ℓ (π ℓ))).card : ℝ) ≤
        (Fintype.card Ω : ℝ) * Real.exp (-4 * ((g * m : ℕ) : ℝ)) := by
    intro W hW
    have hWcard : lam * ((g * m : ℕ) : ℝ) ≤ (W.card : ℝ) := (Finset.mem_filter.mp hW).2
    let x : Fin g → ℝ := fun j =>
      ((Finset.univ.filter (fun i : Fin m => (j, i) ∈ W)).card : ℝ) / (m : ℝ)
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hx_bounds : ∀ j : Fin g, 0 ≤ x j ∧ x j ≤ 1 := fun j => by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hmR]
      exact_mod_cast (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin m => (j, i) ∈ W)))
    have hsumx_eq : (∑ j : Fin g, x j) * (m : ℝ) = (W.card : ℝ) := by
      rw [Finset.sum_mul]
      have h1 : ∀ j : Fin g, x j * (m : ℝ) =
          ((Finset.univ.filter (fun i : Fin m => (j, i) ∈ W)).card : ℝ) := fun j =>
        div_mul_cancel₀ _ (ne_of_gt hmR)
      simp_rw [h1]
      norm_cast
      have hpart : W = (Finset.univ : Finset (Fin g)).biUnion (fun j =>
          (Finset.univ.filter (fun i : Fin m => (j, i) ∈ W)).image (fun i => (j, i))) := by
        ext ⟨j, i⟩; simp
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin g)) : Set (Fin g)) (fun j =>
          (Finset.univ.filter (fun i : Fin m => (j, i) ∈ W)).image (fun i => (j, i))) := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu1 hu2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hu2
        exact hne (congrArg Prod.fst h).symm
      conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
    have hsumx : lam * (g : ℝ) ≤ ∑ j : Fin g, x j := by
      have h1 : lam * (g : ℝ) * (m : ℝ) ≤ (∑ j : Fin g, x j) * (m : ℝ) := by
        rw [hsumx_eq]; push_cast at hWcard; linarith
      exact le_of_mul_le_mul_right h1 hmR
    have hgood_cnt := LS.density x hx_bounds hsumx
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hgood_cnt
    have hsub_I : Finset.univ.filter (fun π : Ω => ∀ ℓ : Fin LS.L, failLine W ℓ (π ℓ)) ⊆
        Finset.univ.filter (fun π : Ω => ∀ ℓ ∈ I, failLine W ℓ (π ℓ)) := fun π hπ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ℓ _ => (Finset.mem_filter.mp hπ).2 ℓ⟩
    have hP_I : ∀ ℓ ∈ I,
        (Fintype.card {π₀ : OnePlace // failLine W ℓ π₀} : ℝ) ≤
          (Fintype.card OnePlace : ℝ) * Real.exp (-2 * ((s * m : ℕ) : ℝ)) := by
      intro ℓ hℓ
      have hℓgood := (Finset.mem_filter.mp (hIsub hℓ)).2
      have hdens_ℓ : ∀ c : Bool × Fin D,
          (lam / 2) * ((s * m : ℕ) : ℝ) ≤
            ((Finset.univ : Finset (Fin s × Fin m)).filter (fun ij => (LS.line ℓ c ij.1, ij.2) ∈ W)).card := by
        intro c
        have hc := hℓgood c
        have hcard_c : ((Finset.univ : Finset (Fin s × Fin m)).filter
              (fun ij => (LS.line ℓ c ij.1, ij.2) ∈ W)).card =
            ∑ i : Fin s, (Finset.univ.filter (fun j : Fin m => (LS.line ℓ c i, j) ∈ W)).card := by
          have hpart : (Finset.univ : Finset (Fin s × Fin m)).filter (fun ij => (LS.line ℓ c ij.1, ij.2) ∈ W) =
              (Finset.univ : Finset (Fin s)).biUnion (fun i =>
                (Finset.univ.filter (fun j : Fin m => (LS.line ℓ c i, j) ∈ W)).image (fun j => (i, j))) := by
            ext ⟨i, j⟩; simp
          have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin s)) : Set (Fin s)) (fun i =>
              (Finset.univ.filter (fun j : Fin m => (LS.line ℓ c i, j) ∈ W)).image (fun j => (i, j))) := by
            intro i₁ _ i₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro u hu1 hu2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu1
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp hu2
            exact hne (congrArg Prod.fst h).symm
          rw [hpart, Finset.card_biUnion hdisj]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
        have hsum_c : (∑ i : Fin s, x (LS.line ℓ c i)) * (m : ℝ) =
            (((Finset.univ : Finset (Fin s × Fin m)).filter
              (fun ij => (LS.line ℓ c ij.1, ij.2) ∈ W)).card : ℝ) := by
          rw [hcard_c, Finset.sum_mul, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ (ne_of_gt hmR)
        rw [← hsum_c, Nat.cast_mul]
        nlinarith
      exact (card_linePlace_many_missed_le (by omega : 0 < s) (by omega : 0 < m) LS ℓ W hdens_ℓ).trans
        (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
    have hpi := card_pi_forall_le (failLine W) I (le_of_lt (Real.exp_pos _)) hP_I
    rw [hIcard, ← Real.exp_nat_mul] at hpi
    have hexp_le : Real.exp (((2 * g : ℕ) : ℝ) * (-2 * ((s * m : ℕ) : ℝ))) ≤
        Real.exp (-4 * ((g * m : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hgm_nn : (0 : ℝ) ≤ (g : ℝ) * (m : ℝ) := by positivity
      push_cast; nlinarith
    calc ((Finset.univ.filter (fun π : Ω => ∀ ℓ : Fin LS.L, failLine W ℓ (π ℓ))).card : ℝ)
        ≤ ((Finset.univ.filter (fun π : Ω => ∀ ℓ ∈ I, failLine W ℓ (π ℓ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_I
      _ = (Fintype.card {π : Ω // ∀ ℓ ∈ I, failLine W ℓ (π ℓ)} : ℝ) := by rw [Fintype.card_subtype]
      _ ≤ (Fintype.card Ω : ℝ) * Real.exp (((2 * g : ℕ) : ℝ) * (-2 * ((s * m : ℕ) : ℝ))) := hpi
      _ ≤ (Fintype.card Ω : ℝ) * Real.exp (-4 * ((g * m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt hΩ_pos)
  -- Union bound over all `W ∈ LargeW` (at most `2^(g*m)` subsets).
  let BadAll : Finset Ω := LargeW.biUnion (fun W =>
    Finset.univ.filter (fun π : Ω => ∀ ℓ : Fin LS.L, failLine W ℓ (π ℓ)))
  have hLargeW_le : (LargeW.card : ℝ) ≤ (2 : ℝ) ^ (g * m) := by
    have h1 : LargeW.card ≤ Fintype.card (Finset (Fin g × Fin m)) := Finset.card_le_univ LargeW
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    exact_mod_cast h1
  have h2exp_lt : (2 : ℝ) * Real.exp (-4) < 1 := by
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 4)]
    linarith
  have hgm_pos : 1 ≤ g * m := Nat.mul_pos hg hm
  have hpow_lt : ((2 : ℝ) * Real.exp (-4)) ^ (g * m) < 1 :=
    pow_lt_one₀ (by positivity) h2exp_lt (by omega)
  have hBad_lt : (BadAll.card : ℝ) < (Fintype.card Ω : ℝ) := by
    calc (BadAll.card : ℝ)
        ≤ ∑ W ∈ LargeW, ((Finset.univ.filter (fun π : Ω => ∀ ℓ : Fin LS.L, failLine W ℓ (π ℓ))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _W ∈ LargeW, (Fintype.card Ω : ℝ) * Real.exp (-4 * ((g * m : ℕ) : ℝ)) :=
          Finset.sum_le_sum hperW
      _ = (LargeW.card : ℝ) * ((Fintype.card Ω : ℝ) * Real.exp (-4 * ((g * m : ℕ) : ℝ))) := by simp
      _ ≤ (2 : ℝ) ^ (g * m) * ((Fintype.card Ω : ℝ) * Real.exp (-4 * ((g * m : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hLargeW_le (by positivity)
      _ = (Fintype.card Ω : ℝ) * ((2 : ℝ) * Real.exp (-4)) ^ (g * m) := by
          rw [mul_pow, ← Real.exp_nat_mul,
              show (-4 : ℝ) * ((g * m : ℕ) : ℝ) = ((g * m : ℕ) : ℝ) * (-4 : ℝ) by ring]
          ring
      _ < (Fintype.card Ω : ℝ) * 1 := mul_lt_mul_of_pos_left hpow_lt hΩ_pos
      _ = (Fintype.card Ω : ℝ) := mul_one _
  have hBad_lt_nat : BadAll.card < (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]; exact_mod_cast hBad_lt
  obtain ⟨π, _, hπnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt_nat
  refine ⟨π, fun W hWcard => ?_⟩
  have hnot_all : ¬ (∀ ℓ : Fin LS.L, failLine W ℓ (π ℓ)) := fun hall =>
    hπnot (Finset.mem_biUnion.mpr ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩)
  dsimp only [failLine] at hnot_all
  push Not at hnot_all
  exact hnot_all

/-- Paper Theorem 2 (Amplification from Theorem 1, Sections 15–17):
Assuming `BipartiteThm1`, for every `0 < c < 1` there exists `η > 0` such that for all
sufficiently large `n`, there is a graph `G` on `Fin n` with
`AllMaximalCliquesAtLeast G (η * n)` and `(1 - c) * n ≤ τ(G)`. -/
theorem thm2_of_bipartite_thm1 (hThm1 : BipartiteThm1) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n),
        AllMaximalCliquesAtLeast G (η * (n : ℝ)) ∧
        (1 - c) * (n : ℝ) ≤ (G.cliqueTransversalNumber : ℝ) := by
  classical
  obtain ⟨a, ha, b, hb, u₀, hH_fam⟩ := hThm1
  intro c hc0 hc1
  let lam : ℝ := c / 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  -- Choose `D ≥ 1` so `(lam / 2) * D * (b / 2) ≥ log 4 + 2`.
  let D : ℕ := max 1 (Nat.ceil (4 * (Real.log 4 + 2) / (lam * b)))
  have hD : 1 ≤ D := le_max_left _ _
  have hD_ge : 4 * (Real.log 4 + 2) / (lam * b) ≤ (D : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  -- Choose `s₀ ≥ 1` so `1 < a * s₀`.
  let s₀ : ℕ := max 1 (Nat.floor (1 / a) + 1)
  have hs₀ : 1 ≤ s₀ := le_max_left _ _
  have hs₀_gt : 1 / a < (s₀ : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one (1 / a)) (by exact_mod_cast le_max_right 1 _)
  -- Obtain a finite line system `LS : LineSystem g D s lam 2` from Section 15.
  obtain ⟨s, hs_ge, g, hg_pos, ⟨LS⟩⟩ := exists_lineSystem hlam hD (by decide : 1 ≤ 2) hs₀
  have hs : 1 ≤ s := le_trans hs₀ hs_ge
  have has_gt : 1 < a * (s : ℝ) := by
    have h1 : 1 / a < (s : ℝ) := lt_of_lt_of_le hs₀_gt (by exact_mod_cast hs_ge)
    have := (div_lt_iff₀ ha).mp h1
    linarith
  -- Choose `η = 1 / (2 * g)` and threshold `N₀`.
  let η : ℝ := 1 / (2 * (g : ℝ))
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hη_pos : 0 < η := by positivity
  refine ⟨η, hη_pos, ?_⟩
  rw [Filter.eventually_atTop]
  let m₀ : ℕ := max 2 (max u₀ (Nat.ceil (2 / b)))
  let N₀ : ℕ := max (2 * g * m₀) (Nat.ceil (2 * (g : ℝ) / c))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_gm₀ : 2 * g * m₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_gc : 2 * (g : ℝ) / c ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  let m : ℕ := n / g
  have hm_ge_m₀ : m₀ ≤ m := by
    rw [Nat.le_div_iff_mul_le hg_pos]
    have h1 : m₀ * g ≤ 2 * g * m₀ := by nlinarith
    omega
  have hm_ge2 : 2 ≤ m := le_trans (le_max_left _ _) hm_ge_m₀
  have hm_ge_u₀ : u₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge_m₀
  have hm_ge_b : 2 / b ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge_m₀)
  have hu_ge_u₀ : u₀ ≤ s * m := le_trans hm_ge_u₀ (Nat.le_mul_of_pos_left m hs)
  -- Fetch bipartite graph `H` on `Fin (s * m) ⊕ Fin (s * m)` from Theorem 1.
  obtain ⟨H, hbl, hbr, hHmin, hHtau⟩ := hH_fam (s * m) hu_ge_u₀
  -- Set `t = Nat.floor (b * (s * m))`, so `t ≤ τ(Hᶜ)` and `(b / 2) * (s * m) ≤ t`.
  let t : ℕ := Nat.floor (b * ((s * m : ℕ) : ℝ))
  have ht_le_tau : t ≤ Hᶜ.cliqueTransversalNumber := Nat.floor_le_of_le hHtau
  have ht_ge : (b / 2) * ((s * m : ℕ) : ℝ) ≤ (t : ℝ) := by
    have hsm_ge_b : 2 / b ≤ ((s * m : ℕ) : ℝ) :=
      le_trans hm_ge_b (by exact_mod_cast Nat.le_mul_of_pos_left m hs)
    have h1 : 2 ≤ b * ((s * m : ℕ) : ℝ) := by
      have := (div_le_iff₀ hb).mp hsm_ge_b; linarith
    have hlt := Nat.lt_floor_add_one (b * ((s * m : ℕ) : ℝ))
    dsimp only [t]; linarith
  -- Verify the per-line exponential hypothesis for `exists_good_placement`.
  have hexp : (4 : ℝ) ^ (s * m) * Real.exp (-(lam / 2) * (D : ℝ) * (t : ℝ)) ≤
      Real.exp (-2 * ((s * m : ℕ) : ℝ)) := by
    have h4pow : (4 : ℝ) ^ (s * m) = Real.exp (((s * m : ℕ) : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [h4pow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hD_ineq : 4 * (Real.log 4 + 2) ≤ (D : ℝ) * (lam * b) := (div_le_iff₀ (mul_pos hlam hb)).mp hD_ge
    have hlamD_nn : 0 ≤ (lam / 2) * (D : ℝ) := by positivity
    have h1 : (lam / 2) * (D : ℝ) * ((b / 2) * ((s * m : ℕ) : ℝ)) ≤ (lam / 2) * (D : ℝ) * (t : ℝ) :=
      mul_le_mul_of_nonneg_left ht_ge hlamD_nn
    have hsm_nn : (0 : ℝ) ≤ ((s * m : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((s * m : ℕ) : ℝ) * (Real.log 4 + 2) ≤ (lam / 2) * (D : ℝ) * ((b / 2) * ((s * m : ℕ) : ℝ)) := by
      have : (Real.log 4 + 2) ≤ (lam / 2) * (D : ℝ) * (b / 2) := by linarith
      nlinarith
    linarith
  -- Extract a good placement `π` via Section 17.
  obtain ⟨π, hπ_good⟩ := exists_good_placement hg_pos hs (by omega : 1 ≤ m) LS hexp
  -- Apply Section 16 to get the base graph `G₀` on `Fin g × Fin m`.
  let k : ℕ := Nat.ceil (lam * ((g * m : ℕ) : ℝ))
  have hma : (m : ℝ) < a * ((s * m : ℕ) : ℝ) := by
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Nat.cast_mul]; nlinarith
  have hgood_k : ∀ W : Finset (Fin g × Fin m), k ≤ W.card →
      ∃ ℓ : Fin LS.L,
        (Finset.univ.filter (fun v : Fin (s * m) ⊕ Fin (s * m) =>
          ∀ d : Fin D, (linePlaceEquiv LS ℓ (π ℓ) (v, d)).1 ∉ W)).card <
        Hᶜ.cliqueTransversalNumber := by
    intro W hWk
    have hW_real : lam * ((g * m : ℕ) : ℝ) ≤ (W.card : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hWk)
    obtain ⟨ℓ, hℓ⟩ := hπ_good W hW_real
    exact ⟨ℓ, lt_of_lt_of_le hℓ ht_le_tau⟩
  obtain ⟨hG₀_min, hG₀_tau⟩ :=
    lineBlowup_properties hg_pos hD hs LS H hbl hbr π hHmin hma hgood_k
  -- Pad from `Fin g × Fin m` to `Fin n` via twin duplication (`comap`).
  let G₀ := assembledGraph (lineHypergraph LS hD hs) (lineLocalFamily LS hD hs H hbl hbr π)
  have hgm_pos : 0 < g * m := Nat.mul_pos hg_pos (by omega : 0 < m)
  have hgm_le_n : g * m ≤ n := Nat.mul_div_le n g
  let eGM : Fin (g * m) ≃ Fin g × Fin m := finProdFinEquiv.symm
  let pad : Fin n → Fin g × Fin m := fun i => eGM ⟨min i.1 (g * m - 1), by omega⟩
  have hpad_surj : Function.Surjective pad := by
    intro w
    let idx := eGM.symm w
    refine ⟨⟨idx.1, by omega⟩, ?_⟩
    dsimp only [pad]
    have hmin : min idx.1 (g * m - 1) = idx.1 := Nat.min_eq_left (by omega)
    simp [hmin, idx]
  refine ⟨(G₀.comap pad)ᶜ, ?_, ?_⟩
  · -- Lower bound on all maximal cliques: `η * n ≤ m ≤ s`.
    have hmin_m : AllMaximalCliquesAtLeast (G₀.comap pad)ᶜ (m : ℝ) :=
      comap_allMaximalCliquesAtLeast hpad_surj hG₀_min
    have hη_le_m : η * (n : ℝ) ≤ (m : ℝ) := by
      have hn_lt : n < g * m + g := by
        have hdiv : g * m + n % g = n := Nat.div_add_mod n g
        have hmod := Nat.mod_lt n hg_pos
        omega
      have hn_le_2gm : n ≤ 2 * g * m := by
        have h1 : g ≤ g * m := Nat.le_mul_of_pos_right g (by omega : 0 < m)
        have h2 : 2 * g * m = g * m + g * m := by ring
        omega
      dsimp only [η]
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (g : ℝ))]
      have : (n : ℝ) ≤ 2 * (g : ℝ) * (m : ℝ) := by exact_mod_cast hn_le_2gm
      linarith
    exact fun sz hsz => le_trans hη_le_m (hmin_m sz hsz)
  · -- Lower bound on clique transversal number: `(1 - c) * n ≤ g * m + 1 - k ≤ τ(G)`.
    have htau_ge : g * m + 1 - k ≤ (G₀.comap pad)ᶜ.cliqueTransversalNumber :=
      le_trans hG₀_tau (comap_compl_cliqueTransversalNumber_ge hpad_surj)
    have hk_lt : (k : ℝ) < lam * ((g * m : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hk_le_gm1 : k ≤ g * m + 1 := by
      have h1 : lam * ((g * m : ℕ) : ℝ) < ((g * m : ℕ) : ℝ) := by
        have hgmR : (0 : ℝ) < ((g * m : ℕ) : ℝ) := by exact_mod_cast hgm_pos
        dsimp only [lam]; nlinarith
      have h2 : (k : ℝ) < ((g * m + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_one]; linarith
      exact le_of_lt (by exact_mod_cast h2)
    have htau_real : (1 - lam) * ((g * m : ℕ) : ℝ) ≤ ((G₀.comap pad)ᶜ.cliqueTransversalNumber : ℝ) := by
      have h1 : ((g * m + 1 - k : ℕ) : ℝ) ≤ ((G₀.comap pad)ᶜ.cliqueTransversalNumber : ℝ) := by
        exact_mod_cast htau_ge
      rw [Nat.cast_sub hk_le_gm1, Nat.cast_add, Nat.cast_one] at h1
      linarith
    have hn_lt_gm_g : (n : ℝ) < ((g * m : ℕ) : ℝ) + (g : ℝ) := by
      have : n < g * m + g := by
        have hdiv : g * m + n % g = n := Nat.div_add_mod n g
        have hmod := Nat.mod_lt n hg_pos
        omega
      exact_mod_cast this
    have hcn_ge : 2 * (g : ℝ) ≤ c * (n : ℝ) := by linarith [(div_le_iff₀ hc0).mp hn_gc]
    have h1lam_pos : 0 < 1 - lam := by dsimp only [lam]; linarith
    have hfinal : (1 - c) * (n : ℝ) ≤ (1 - lam) * ((g * m : ℕ) : ℝ) := by
      have h1 : (1 - lam) * ((n : ℝ) - (g : ℝ)) ≤ (1 - lam) * ((g * m : ℕ) : ℝ) := by nlinarith
      dsimp only [lam] at h1 ⊢
      nlinarith
    exact le_trans hfinal htau_real

/-- Exact `formal-conjectures` Part II Theorem (from Theorem 1):
Assuming `BipartiteThm1`, for every `0 < c < 1`,
`cliqueThreshold c =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ))`. -/
theorem erdos_611_parts_ii_of_bipartite_thm1 (hThm1 : BipartiteThm1) :
    ∀ c : ℝ, 0 < c → c < 1 →
      (fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) :=
  erdos_611_parts_ii_of_linear_threshold (thm2_of_bipartite_thm1 hThm1)

end Erdos611Part2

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

/-! ### Section 1: Basic API for Maximal Cliques, Transversals, and Complement Duality -/

lemma cliqueTransversalNumber_le_of_transversal {V : Type} {G : SimpleGraph V}
    {T : Finset V} (hT : G.IsCliqueTransversal T) :
    G.cliqueTransversalNumber ≤ T.card := by
  exact Nat.sInf_le ⟨T, hT, rfl⟩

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

lemma exists_maximal_clique_superset {V : Type} [Fintype V] (G : SimpleGraph V)
    (s : Finset V) (hs : G.IsClique (s : Set V)) :
    ∃ K : Finset V, s ⊆ K ∧ Maximal (fun t : Finset V => G.IsClique (t : Set V)) K := by
  classical
  let S : Finset (Finset V) := Finset.univ.filter (fun t => s ⊆ t ∧ G.IsClique (t : Set V))
  have hS : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hs⟩⟩
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image S Finset.card hS
  have hKfilt := Finset.mem_filter.mp hKmem
  refine ⟨K, hKfilt.2.1, hKfilt.2.2, ?_⟩
  intro t ht hKt
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKfilt.2.1.trans hKt, ht⟩
  have hcard : t.card ≤ K.card := hKmax t htS
  exact (Finset.eq_of_subset_of_card_le hKt hcard).symm.subset

lemma exists_nonadj_of_not_mem_maximal_clique {V : Type} {G : SimpleGraph V}
    {K : Finset V} (hK : Maximal (fun t : Finset V => G.IsClique (t : Set V)) K)
    {v : V} (hv : v ∉ K) :
    ∃ w ∈ K, ¬ G.Adj v w := by
  classical
  by_contra hall
  push Not at hall
  have hcl : G.IsClique ((insert v K : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hall b hb
    · exact (hall a ha).symm
    · exact hK.1 ha hb hab
  have hsub : insert v K ⊆ K := hK.2 hcl (Finset.subset_insert v K)
  exact hv (hsub (Finset.mem_insert_self v K))

lemma isClique_compl_iff_isIndepSet {V : Type} (G : SimpleGraph V) (s : Finset V) :
    Gᶜ.IsClique (s : Set V) ↔ G.IsIndepSet (s : Set V) := by
  constructor
  · intro h a ha b hb hab
    have := h ha hb hab
    simp only [compl_adj] at this
    exact this.2
  · intro h a ha b hb hab
    simp only [compl_adj]
    exact ⟨hab, h ha hb hab⟩

lemma maximal_clique_compl_iff {V : Type} (G : SimpleGraph V) (s : Finset V) :
    Maximal (fun t : Finset V => Gᶜ.IsClique (t : Set V)) s ↔
      Maximal (fun t : Finset V => G.IsIndepSet (t : Set V)) s := by
  simp only [Maximal, isClique_compl_iff_isIndepSet]

/-! ### Section 2: Bollobás–Erdős Threshold Theorem (`erdos_611.variants.bollobas_erdos`) -/

/--
Bollobás–Erdős (1992): If every maximal clique of a graph `G` on `n` vertices has at least
`n + 3 - 2√n` vertices, then `τ(G) = 1`.

Proof via minimal empty-intersection family of maximal cliques `K_1, ..., K_r`:
For each `j`, pick `v_j ∈ ⋂_{i ≠ j} K_i \ K_j` and a non-neighbor `w_j ∈ K_j` of `v_j`.
Then `w_1, ..., w_r` are pairwise distinct with `w_i ∉ K_j` for all `i ≠ j`, while every
other vertex misses at least one `K_j`. Double-counting non-members of `K_1, ..., K_r` gives
`r(r - 1) + (n - r) ≤ r · t` where `t = n - k`, so `n ≤ r(t + 2 - r) ≤ ((t + 2)/2)^2`,
yielding `k ≤ n + 2 - 2√n`, contradicting `k ≥ n + 3 - 2√n`.
-/
theorem erdos_611.variants.bollobas_erdos :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G ((n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ)) →
        G.cliqueTransversalNumber = 1 := by
  intro n G hall
  classical
  -- First, note that every maximal clique has size ≥ n + 3 - 2√n ≥ 2.
  have hge2_real : (2 : ℝ) ≤ (n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ) := by
    have hsq : 0 ≤ (Real.sqrt (n : ℝ) - 1) ^ 2 := sq_nonneg _
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [Real.sq_sqrt hnn]
  -- Existence of at least one maximal clique, hence τ(G) ≥ 1.
  obtain ⟨K0, -, hK0max⟩ := exists_maximal_clique_superset G ∅ (by simp)
  have hK0ge : (n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ) ≤ (K0.card : ℝ) :=
    hall K0.card ⟨K0, hK0max, rfl⟩
  have hK0ge2 : 2 ≤ K0.card := by
    have : (2 : ℝ) ≤ (K0.card : ℝ) := le_trans hge2_real hK0ge
    exact_mod_cast this
  have htau_ge1 : 1 ≤ G.cliqueTransversalNumber := by
    apply cliqueTransversalNumber_ge_of_avoid
    intro T hT
    have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hTe
    exact ⟨K0, ⟨hK0max, hK0ge2⟩, by simp⟩
  -- It suffices to show ∃ v, ∀ K maximal clique, v ∈ K (giving τ(G) ≤ 1).
  suffices hcommon : ∃ v : Fin n, ∀ K : Finset (Fin n),
      Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) K → v ∈ K by
    obtain ⟨v, hv⟩ := hcommon
    have htau_le1 : G.cliqueTransversalNumber ≤ 1 := by
      have htr : G.IsCliqueTransversal {v} := by
        intro s hs
        exact ⟨v, hv s hs.1, Finset.mem_singleton_self v⟩
      simpa using cliqueTransversalNumber_le_of_transversal htr
    omega
  -- Suppose for contradiction that no single vertex lies in all maximal cliques.
  by_contra hno
  push Not at hno
  -- Let M be the finset of all maximal cliques of G.
  let M : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun K => Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) K)
  have hM_empty_inter : ∀ v : Fin n, ∃ K ∈ M, v ∉ K := by
    intro v
    obtain ⟨K, hKmax, hvK⟩ := hno v
    exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hKmax⟩, hvK⟩
  -- Choose a minimal subcollection F ⊆ M whose intersection is empty.
  let Good : Finset (Finset (Finset (Fin n))) :=
    M.powerset.filter (fun F => ∀ v : Fin n, ∃ K ∈ F, v ∉ K)
  have hGood_ne : Good.Nonempty :=
    ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self M, hM_empty_inter⟩⟩
  obtain ⟨F, hFmem, hFmin⟩ := Finset.exists_min_image Good Finset.card hGood_ne
  have hFfilt := Finset.mem_filter.mp hFmem
  have hFsubM : F ⊆ M := Finset.mem_powerset.mp hFfilt.1
  have hFcover : ∀ v : Fin n, ∃ K ∈ F, v ∉ K := hFfilt.2
  -- Every K ∈ F is a maximal clique, and F is nonempty (in fact F.card ≥ 2).
  have hF_isMax : ∀ K ∈ F, Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) K := by
    intro K hKF
    exact (Finset.mem_filter.mp (hFsubM hKF)).2
  -- By minimality of F, for each K ∈ F there exists v_K ∈ (⋂_{J ∈ F \ {K}} J) \ K.
  have h_exists_v : ∀ K ∈ F, ∃ v : Fin n, v ∉ K ∧ ∀ J ∈ F, J ≠ K → v ∈ J := by
    intro K hKF
    by_contra hnone
    push Not at hnone
    have hFer : F.erase K ∈ Good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset K F).trans hFsubM), ?_⟩
      intro v
      by_cases hvK : v ∈ K
      · obtain ⟨J, hJF, hvJ⟩ := hFcover v
        have hJK : J ≠ K := fun h => hvJ (h ▸ hvK)
        exact ⟨J, Finset.mem_erase.mpr ⟨hJK, hJF⟩, hvJ⟩
      · obtain ⟨J, hJF, hJK, hvJ⟩ := hnone v hvK
        exact ⟨J, Finset.mem_erase.mpr ⟨hJK, hJF⟩, hvJ⟩
    have hle := hFmin (F.erase K) hFer
    have hlt : (F.erase K).card < F.card := Finset.card_erase_lt_of_mem hKF
    omega
  -- For each K ∈ F, pick v_K and a non-neighbor w_K ∈ K of v_K.
  have h_exists_w : ∀ K ∈ F, ∃ w : Fin n, w ∈ K ∧ ∀ J ∈ F, J ≠ K → w ∉ J := by
    intro K hKF
    obtain ⟨v, hvK, hvother⟩ := h_exists_v K hKF
    obtain ⟨w, hwK, hvw⟩ := exists_nonadj_of_not_mem_maximal_clique (hF_isMax K hKF) hvK
    refine ⟨w, hwK, ?_⟩
    intro J hJF hJK hwJ
    have hvJ : v ∈ J := hvother J hJF hJK
    have hvw_ne : v ≠ w := fun h => hvK (h ▸ hwK)
    exact hvw ((hF_isMax J hJF).1 hvJ hwJ hvw_ne)
  -- Choose w : F → Fin n via Classical.choose.
  choose w hw_mem hw_not_mem using h_exists_w
  -- The map K ↦ w K hKF is injective on F.
  let W : Finset (Fin n) := F.attach.image (fun x => w x.1 x.2)
  have hW_card : W.card = F.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro ⟨K1, hK1⟩ ⟨K2, hK2⟩ heq
      dsimp at heq
      by_contra hne
      have hKne : K1 ≠ K2 := fun h => hne (Subtype.ext h)
      have h1 : w K1 hK1 ∈ K1 := hw_mem K1 hK1
      have h2 : w K2 hK2 ∉ K1 := hw_not_mem K2 hK2 K1 hK1 hKne
      exact h2 (heq ▸ h1)
  -- Count pairs (v, K) with K ∈ F and v ∉ K in two ways.
  -- Lower bound: each v ∈ W misses F.card - 1 cliques in F; each v ∉ W misses ≥ 1 clique in F.
  have hmiss_W : ∀ v ∈ W, F.card - 1 ≤ (F.filter (fun K => v ∉ K)).card := by
    intro v hvW
    obtain ⟨⟨K0, hK0F⟩, -, rfl⟩ := Finset.mem_image.mp hvW
    have hsub : F.erase K0 ⊆ F.filter (fun K => w K0 hK0F ∉ K) := by
      intro J hJ
      rw [Finset.mem_erase] at hJ
      exact Finset.mem_filter.mpr ⟨hJ.2, hw_not_mem K0 hK0F J hJ.2 hJ.1⟩
    calc F.card - 1 = (F.erase K0).card := (Finset.card_erase_of_mem hK0F).symm
      _ ≤ (F.filter (fun K => w K0 hK0F ∉ K)).card := Finset.card_le_card hsub
  have hmiss_all : ∀ v : Fin n, 1 ≤ (F.filter (fun K => v ∉ K)).card := by
    intro v
    obtain ⟨K, hKF, hvK⟩ := hFcover v
    exact Finset.card_pos.mpr ⟨K, Finset.mem_filter.mpr ⟨hKF, hvK⟩⟩
  -- Double counting sum: ∑_{K ∈ F} (n - K.card) = ∑_{v : Fin n} #{K ∈ F | v ∉ K}.
  have hdouble : ∑ K ∈ F, (Finset.univ \ K).card =
      ∑ v : Fin n, (F.filter (fun K => v ∉ K)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    congr 1
    ext K
    have heq : Finset.univ \ K = Finset.univ.filter (fun x : Fin n => x ∉ K) := by
      ext x; simp
    rw [heq, Finset.sum_filter]
  -- Lower bound on ∑_{v : Fin n} #{K ∈ F | v ∉ K}.
  have hF_pos : 1 ≤ F.card := by
    obtain ⟨v0⟩ : Nonempty (Fin n) := by
      have : 0 < K0.card := by omega
      obtain ⟨v, _⟩ := Finset.card_pos.mp this
      exact ⟨v⟩
    obtain ⟨K, hKF, _⟩ := hFcover v0
    exact Finset.card_pos.mpr ⟨K, hKF⟩
  have hlower : F.card * (F.card - 1) + (n - F.card) ≤
      ∑ v : Fin n, (F.filter (fun K => v ∉ K)).card := by
    have hsplit : ∑ v : Fin n, (F.filter (fun K => v ∉ K)).card =
        (∑ v ∈ W, (F.filter (fun K => v ∉ K)).card) +
        (∑ v ∈ Finset.univ \ W, (F.filter (fun K => v ∉ K)).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      exact (Finset.union_sdiff_of_subset (Finset.subset_univ W)).symm
    rw [hsplit]
    have h1 : F.card * (F.card - 1) ≤ ∑ v ∈ W, (F.filter (fun K => v ∉ K)).card := by
      calc F.card * (F.card - 1)
          = W.card * (F.card - 1) := by rw [hW_card]
        _ = ∑ _v ∈ W, (F.card - 1) := by simp
        _ ≤ ∑ v ∈ W, (F.filter (fun K => v ∉ K)).card := Finset.sum_le_sum hmiss_W
    have h2 : n - F.card ≤ ∑ v ∈ Finset.univ \ W, (F.filter (fun K => v ∉ K)).card := by
      have hcard_diff : (Finset.univ \ W).card = n - F.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hW_card]
      calc n - F.card
          = (Finset.univ \ W).card * 1 := by rw [hcard_diff, mul_one]
        _ = ∑ _v ∈ Finset.univ \ W, 1 := by simp
        _ ≤ ∑ v ∈ Finset.univ \ W, (F.filter (fun K => v ∉ K)).card :=
            Finset.sum_le_sum (fun v _ => hmiss_all v)
    exact add_le_add h1 h2
  -- Cast to ℝ and apply the hypothesis `K.card ≥ n + 3 - 2√n` for every K ∈ F.
  have hupper_real : (∑ K ∈ F, ((Finset.univ \ K).card : ℝ)) ≤
      (F.card : ℝ) * (2 * Real.sqrt (n : ℝ) - 3) := by
    calc (∑ K ∈ F, ((Finset.univ \ K).card : ℝ))
        ≤ ∑ _K ∈ F, (2 * Real.sqrt (n : ℝ) - 3) := by
          apply Finset.sum_le_sum
          intro K hKF
          have hKge : (n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ) ≤ (K.card : ℝ) :=
            hall K.card ⟨K, hF_isMax K hKF, rfl⟩
          have hdiff : (Finset.univ \ K).card = n - K.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hKle : K.card ≤ n := by
            simpa using Finset.card_le_univ K
          rw [hdiff, Nat.cast_sub hKle]
          linarith
      _ = (F.card : ℝ) * (2 * Real.sqrt (n : ℝ) - 3) := by simp; ring
  -- Combine lower and upper bounds in ℝ to get a contradiction!
  have hlower_real : (F.card : ℝ) * ((F.card : ℝ) - 1) + ((n : ℝ) - (F.card : ℝ)) ≤
      (∑ K ∈ F, ((Finset.univ \ K).card : ℝ)) := by
    have hWle : F.card ≤ n := by
      rw [← hW_card]
      simpa using Finset.card_le_univ W
    have hnat : F.card * (F.card - 1) + (n - F.card) ≤ ∑ K ∈ F, (Finset.univ \ K).card := by
      rw [hdouble]
      exact hlower
    have hcast : ((F.card * (F.card - 1) + (n - F.card) : ℕ) : ℝ) ≤
        ((∑ K ∈ F, (Finset.univ \ K).card : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub hF_pos, Nat.cast_sub hWle] at hcast
    exact hcast
  have hcomb : (F.card : ℝ) * ((F.card : ℝ) - 1) + ((n : ℝ) - (F.card : ℝ)) ≤
      (F.card : ℝ) * (2 * Real.sqrt (n : ℝ) - 3) := le_trans hlower_real hupper_real
  -- Rearranging: (r - √n)^2 + r ≤ 0, impossible since r ≥ 1!
  have hsq_nn : (0 : ℝ) ≤ ((F.card : ℝ) - Real.sqrt (n : ℝ)) ^ 2 := sq_nonneg _
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hr_ge1 : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF_pos
  nlinarith [Real.sq_sqrt hnn]

/-! ### Section 3: Sharpness of Bollobás–Erdős (`erdos_611.variants.bollobas_erdos_sharp`) -/

/-- The corona graph `K_m ∘ \overline{K}_{m-1}` on `Fin m × Fin m`:
vertices `(i, 0)` form a clique `K_m`, and each `(i, j)` with `j ≠ 0` is a leaf
adjacent solely to `(i, 0)`. -/
def coronaGraph (m : ℕ) : SimpleGraph (Fin m × Fin m) where
  Adj u v :=
    (u.2.val = 0 ∧ v.2.val = 0 ∧ u.1 ≠ v.1) ∨
    (u.1 = v.1 ∧ u.2.val = 0 ∧ v.2.val ≠ 0) ∨
    (u.1 = v.1 ∧ v.2.val = 0 ∧ u.2.val ≠ 0)
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨h1.symm, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1.symm, h2, h3⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, hne⟩ | ⟨_, h0, hne⟩ | ⟨_, h0, hne⟩
    · exact hne rfl
    · exact hne h0
    · exact hne h0⟩

/-- Every maximal independent set of `coronaGraph m` (`m ≥ 2`) has size at least `m^2 + 2 - 2m`. -/
lemma coronaGraph_max_indep_card {m : ℕ} (hm : 2 ≤ m) {S : Finset (Fin m × Fin m)}
    (hS : Maximal (fun t : Finset (Fin m × Fin m) => (coronaGraph m).IsIndepSet (t : Set _)) S) :
    m ^ 2 + 2 - 2 * m ≤ S.card := by
  classical
  -- At most one center `(i, 0)` can lie in `S` because centers form a clique.
  by_cases hex : ∃ i : Fin m, (i, ⟨0, by omega⟩) ∈ S
  · obtain ⟨i0, hi0⟩ := hex
    -- Every non-center `(j, k)` with `j ≠ i0` and `k ≠ 0` must lie in `S`.
    let T : Finset (Fin m × Fin m) :=
      insert (i0, ⟨0, by omega⟩)
        (Finset.univ.filter (fun u : Fin m × Fin m => u.1 ≠ i0 ∧ u.2.val ≠ 0))
    have hTsub : T ⊆ S := by
      intro u hu
      simp only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with rfl | ⟨h1, h2⟩
      · exact hi0
      · by_contra huS
        -- If `u ∉ S`, then `insert u S` is still independent (its only neighbor is `(u.1, 0) ∉ S`).
        have hcl : (coronaGraph m).IsIndepSet ((insert u S : Finset _) : Set _) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          have hno_u : ∀ x ∈ S, ¬ (coronaGraph m).Adj u x := by
            intro x hx hadj
            rcases hadj with ⟨hu0, _, _⟩ | ⟨_, hu0, _⟩ | ⟨hux1, hx0, _⟩
            · exact h2 hu0
            · exact h2 hu0
            · have hx_eq : x = (u.1, ⟨0, by omega⟩) := Prod.ext hux1.symm (Fin.ext hx0)
              rw [hx_eq] at hx
              have hadj_c : (coronaGraph m).Adj (i0, ⟨0, by omega⟩) (u.1, ⟨0, by omega⟩) :=
                Or.inl ⟨rfl, rfl, h1.symm⟩
              exact hS.1 hi0 hx (fun h => h1 (congrArg Prod.fst h).symm) hadj_c
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact hno_u b hb
          · exact fun hadj => hno_u a ha hadj.symm
          · exact hS.1 ha hb hab
        exact huS (hS.2 hcl (Finset.subset_insert u S) (Finset.mem_insert_self u S))
    have hTcard : T.card = 1 + (m - 1) * (m - 1) := by
      have hnotmem : (i0, (⟨0, by omega⟩ : Fin m)) ∉
          Finset.univ.filter (fun u : Fin m × Fin m => u.1 ≠ i0 ∧ u.2.val ≠ 0) := by
        simp
      rw [Finset.card_insert_of_notMem hnotmem]
      have hprod : Finset.univ.filter (fun u : Fin m × Fin m => u.1 ≠ i0 ∧ u.2.val ≠ 0) =
          (Finset.univ.filter (fun a : Fin m => a ≠ i0)) ×ˢ
          (Finset.univ.filter (fun b : Fin m => b.val ≠ 0)) := by
        ext ⟨a, b⟩
        simp
      rw [hprod, Finset.card_product]
      have hc1 : (Finset.univ.filter (fun a : Fin m => a ≠ i0)).card = m - 1 := by
        have : Finset.univ.filter (fun a : Fin m => a ≠ i0) = Finset.univ.erase i0 := by
          ext a; simp [and_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hc2 : (Finset.univ.filter (fun b : Fin m => b.val ≠ 0)).card = m - 1 := by
        have : Finset.univ.filter (fun b : Fin m => b.val ≠ 0) =
            Finset.univ.erase (⟨0, by omega⟩ : Fin m) := by
          ext b; simp [Fin.ext_iff, and_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hc1, hc2]
      omega
    have hle : T.card ≤ S.card := Finset.card_le_card hTsub
    rw [hTcard] at hle
    have hsq : m ^ 2 + 2 - 2 * m ≤ 1 + (m - 1) * (m - 1) := by
      have hm1 : 1 ≤ m := by omega
      have h2m : 2 * m ≤ m ^ 2 + 2 := by nlinarith
      zify [hm1, h2m]
      nlinarith
    omega
  · -- No center `(i, 0)` lies in `S`; then every leaf `(i, j)` with `j ≠ 0` must lie in `S`.
    push Not at hex
    let L : Finset (Fin m × Fin m) :=
      Finset.univ.filter (fun u : Fin m × Fin m => u.2.val ≠ 0)
    have hLsub : L ⊆ S := by
      intro u hu
      have hu2 : u.2.val ≠ 0 := (Finset.mem_filter.mp hu).2
      by_contra huS
      have hcl : (coronaGraph m).IsIndepSet ((insert u S : Finset _) : Set _) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        have hno_u : ∀ x ∈ S, ¬ (coronaGraph m).Adj u x := by
          intro x hx hadj
          rcases hadj with ⟨hu0, _, _⟩ | ⟨_, hu0, _⟩ | ⟨hux1, hx0, _⟩
          · exact hu2 hu0
          · exact hu2 hu0
          · have hx_eq : x = (u.1, ⟨0, by omega⟩) := Prod.ext hux1.symm (Fin.ext hx0)
            exact hex u.1 (hx_eq ▸ hx)
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact hno_u b hb
        · exact fun hadj => hno_u a ha hadj.symm
        · exact hS.1 ha hb hab
      exact huS (hS.2 hcl (Finset.subset_insert u S) (Finset.mem_insert_self u S))
    have hLcard : L.card = m * (m - 1) := by
      have hprod : L = Finset.univ ×ˢ (Finset.univ.filter (fun b : Fin m => b.val ≠ 0)) := by
        ext ⟨a, b⟩; simp [L]
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hc2 : (Finset.univ.filter (fun b : Fin m => b.val ≠ 0)).card = m - 1 := by
        have : Finset.univ.filter (fun b : Fin m => b.val ≠ 0) =
            Finset.univ.erase (⟨0, by omega⟩ : Fin m) := by
          ext b; simp [Fin.ext_iff, and_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hc2]
    have hle : L.card ≤ S.card := Finset.card_le_card hLsub
    rw [hLcard] at hle
    have hsq : m ^ 2 + 2 - 2 * m ≤ m * (m - 1) := by
      have hm1 : 1 ≤ m := by omega
      have h2m : 2 * m ≤ m ^ 2 + 2 := by nlinarith
      zify [hm1, h2m]
      nlinarith
    omega

/-- Sharpness of the Bollobás–Erdős threshold at `n = m^2` (`m ≥ 2`). -/
theorem erdos_611.variants.bollobas_erdos_sharp :
    ∀ m : ℕ, 2 ≤ m → ∃ G : SimpleGraph (Fin (m ^ 2)),
      AllMaximalCliquesAtLeast G ((m : ℝ) ^ 2 + 2 - 2 * (m : ℝ)) ∧
        2 ≤ G.cliqueTransversalNumber := by
  intro m hm
  classical
  let e : Fin (m ^ 2) ≃ Fin m × Fin m :=
    (finCongr (sq m)).trans finProdFinEquiv.symm
  let H : SimpleGraph (Fin (m ^ 2)) := (coronaGraph m).comap e
  refine ⟨Hᶜ, ?_, ?_⟩
  · -- Part 1: Every maximal clique of `Hᶜ` has size ≥ m^2 + 2 - 2m.
    intro s ⟨S, hSmax, hScard⟩
    rw [maximal_clique_compl_iff] at hSmax
    -- Transport maximal independent set `S` along `e` to `coronaGraph m`.
    have hSimg : Maximal (fun t : Finset (Fin m × Fin m) => (coronaGraph m).IsIndepSet (t : Set _))
        (S.image e) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, rfl⟩ := hb
        have hxy : x ≠ y := fun h => hab (congrArg e h)
        exact hSmax.1 hx hy hxy
      · intro t ht hsub
        have ht_pre : H.IsIndepSet ((t.image e.symm : Finset _) : Set _) := by
          intro x hx y hy hxy
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := hy
          have hab : a ≠ b := fun h => hxy (congrArg e.symm h)
          change ¬ (coronaGraph m).Adj (e (e.symm a)) (e (e.symm b))
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact ht ha hb hab
        have hSsub : S ⊆ t.image e.symm := by
          intro x hx
          exact Finset.mem_image.mpr ⟨e x, hsub (Finset.mem_image_of_mem e hx), e.symm_apply_apply x⟩
        have hback := hSmax.2 ht_pre hSsub
        intro a ha
        have haS : e.symm a ∈ S := hback (Finset.mem_image_of_mem e.symm ha)
        simpa using Finset.mem_image_of_mem e haS
    have hcard_ge := coronaGraph_max_indep_card hm hSimg
    rw [Finset.card_image_of_injective S e.injective, hScard] at hcard_ge
    have h2m : 2 * m ≤ m ^ 2 + 2 := by nlinarith
    have hcast : ((m ^ 2 + 2 - 2 * m : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcard_ge
    rw [Nat.cast_sub h2m] at hcast
    push_cast at hcast
    linarith
  · -- Part 2: `2 ≤ Hᶜ.cliqueTransversalNumber` (no single vertex hits all big maximal cliques).
    apply cliqueTransversalNumber_ge_of_avoid
    intro T hT
    -- Every vertex in `coronaGraph m` has at least one neighbor, so no single vertex is in every MIS.
    have hex_avoid_one : ∀ v : Fin (m ^ 2), ∃ S : Finset (Fin (m ^ 2)),
        Hᶜ.IsBigMaximalClique S ∧ v ∉ S := by
      intro v
      -- Find a neighbor `u` of `v` in `H`!
      have hex_nbr : ∃ u : Fin (m ^ 2), H.Adj v u := by
        by_cases hv0 : (e v).2.val = 0
        · refine ⟨e.symm ((e v).1, ⟨1, by omega⟩), ?_⟩
          change (coronaGraph m).Adj (e v) (e (e.symm ((e v).1, ⟨1, by omega⟩)))
          rw [Equiv.apply_symm_apply]
          exact Or.inr (Or.inl ⟨rfl, hv0, by simp⟩)
        · refine ⟨e.symm ((e v).1, ⟨0, by omega⟩), ?_⟩
          change (coronaGraph m).Adj (e v) (e (e.symm ((e v).1, ⟨0, by omega⟩)))
          rw [Equiv.apply_symm_apply]
          exact Or.inr (Or.inr ⟨rfl, rfl, hv0⟩)
      obtain ⟨u, hvu⟩ := hex_nbr
      obtain ⟨S, huS, hSmax⟩ := exists_maximal_clique_superset Hᶜ {u} (by simp)
      have hvS : v ∉ S := by
        intro hvS
        have hvu_ne : v ≠ u := H.ne_of_adj hvu
        have hadj := hSmax.1 hvS (huS (Finset.mem_singleton_self u)) hvu_ne
        exact hadj.2 hvu
      -- S has size ≥ m^2 + 2 - 2m ≥ 2.
      have hSmaxI := (maximal_clique_compl_iff H S).mp hSmax
      have hSimg : Maximal (fun t : Finset (Fin m × Fin m) => (coronaGraph m).IsIndepSet (t : Set _))
          (S.image e) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
          obtain ⟨x, hx, rfl⟩ := ha
          obtain ⟨y, hy, rfl⟩ := hb
          exact hSmaxI.1 hx hy (fun h => hab (congrArg e h))
        · intro t ht hsub
          have ht_pre : H.IsIndepSet ((t.image e.symm : Finset _) : Set _) := by
            intro x hx y hy hxy
            simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
            obtain ⟨a, ha, rfl⟩ := hx
            obtain ⟨b, hb, rfl⟩ := hy
            change ¬ (coronaGraph m).Adj (e (e.symm a)) (e (e.symm b))
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact ht ha hb (fun h => hxy (congrArg e.symm h))
          have hSsub : S ⊆ t.image e.symm := fun x hx =>
            Finset.mem_image.mpr ⟨e x, hsub (Finset.mem_image_of_mem e hx), e.symm_apply_apply x⟩
          intro a ha
          simpa using Finset.mem_image_of_mem e (hSmaxI.2 ht_pre hSsub (Finset.mem_image_of_mem e.symm ha))
      have hScard := coronaGraph_max_indep_card hm hSimg
      rw [Finset.card_image_of_injective S e.injective] at hScard
      have hge2 : 2 ≤ S.card := by
        have : 2 * m ≤ m ^ 2 := by nlinarith
        omega
      exact ⟨S, ⟨hSmax, hge2⟩, hvS⟩
    by_cases hTe : T = ∅
    · subst hTe
      obtain ⟨S, hS, _⟩ := hex_avoid_one ⟨0, by nlinarith⟩
      exact ⟨S, hS, by simp⟩
    · have hcard1 : T.card = 1 := by
        have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTe)
        omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨S, hS, hvS⟩ := hex_avoid_one v
      refine ⟨S, hS, ?_⟩
      intro x hx hxT
      rw [Finset.mem_singleton] at hxT
      exact hvS (hxT ▸ hx)

/-! ### Section 4: Unconditional Unified Resolution of Erdős Problem #611 (Parts I & II) -/

/-- Exact answer function for `erdos_611.parts.ii`: `k_c(n) = Θ(n)`. -/
def erdos_611.parts.ii.answer (_c : ℝ) : ℕ → ℝ := fun n => (n : ℝ)

/-- Glue lemma bridging `Erdos611Stage12Bridge.BipartiteThm1` to `Erdos611Part2.BipartiteThm1`.
Both predicates are definitionally identical once `AllMaximalCliquesAtLeast` is unfolded. -/
theorem bipartite_thm1_bridge : Erdos611Part2.BipartiteThm1 :=
  Erdos611Stage12Bridge.bipartite_thm1

/-- **Unconditional Part I Disproof (Verbatim `fc 611` `erdos_611.parts.i`)**:
Disproves the conjecture that every graph on `n` vertices whose maximal cliques all have size
at least `c * n` has clique transversal number `τ(G) ≤ ε * n` for arbitrarily small `ε > 0`. -/
theorem erdos_611_parts_i_disproved :
    ¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)) :=
  Erdos611Stage12Bridge.erdos_611_parts_i_disproved

/-- **Unconditional Part I Disproof (Strict `<` Variant)**:
Immediate corollary of `erdos_611_parts_i_disproved` with strict inequality `< ε * n`. -/
theorem erdos_611_parts_i_strict_disproved :
    ¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) < ε * (n : ℝ)) := by
  intro h
  apply erdos_611_parts_i_disproved
  intro c hc ε hε
  filter_upwards [h c hc ε hε] with n hn G hG
  exact le_of_lt (hn G hG)

/-- **Unconditional Part II Complete Resolution (Verbatim `fc 611` `erdos_611.parts.ii`)**:
For every `0 < c < 1`, the clique threshold satisfies `cliqueThreshold c n = Θ(n)`. -/
theorem erdos_611_parts_ii_complete :
    ∀ c : ℝ, 0 < c → c < 1 →
      (fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ)) :=
  Erdos611Part2.erdos_611_parts_ii_of_bipartite_thm1 bipartite_thm1_bridge

/-- Alias matching the exact `FormalConjectures/ErdosProblems/611.lean` Part II name and type. -/
theorem erdos_611.parts.ii :
    ∀ c : ℝ, 0 < c → c < 1 →
      (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] erdos_611.parts.ii.answer c :=
  erdos_611_parts_ii_complete

/-- **Complete Unconditional Resolution of Erdős Problem #611 (`¬ parts.i ∧ parts.ii`)**:
Combines the verbatim `fc 611` Part I disproof and Part II asymptotic `Θ(n)` theorem. -/
theorem erdos_611_complete_resolution :
    (¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ))) ∧
    (∀ c : ℝ, 0 < c → c < 1 →
      (fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ))) :=
  ⟨erdos_611_parts_i_disproved, erdos_611_parts_ii_complete⟩

/-- **Complete Unconditional Resolution (Strict `<` Part I Variant ∧ Part II)**. -/
theorem erdos_611_complete_resolution_strict :
    (¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) < ε * (n : ℝ))) ∧
    (∀ c : ℝ, 0 < c → c < 1 →
      (fun n : ℕ => (cliqueThreshold c n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ))) :=
  ⟨erdos_611_parts_i_strict_disproved, erdos_611_parts_ii_complete⟩

end Erdos611
