module

public import Mathlib
public import JSP000496.Part1

@[expose] public section

open scoped BigOperators
open Filter SimpleGraph

namespace Erdos611Stage12Bridge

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

end
