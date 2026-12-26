/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.CellProbe.Randomized
import CslibFrontier.Computability.QueryComplexity.YaoExpected
import CslibFrontier.Probability.Minimax.Pareto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Expected-cost Yao on empty coordinates, infinite families, and cell-probe workloads -/

set_option linter.privateModule false

open Cslib Convexity Cslib.QueryComplexity

-- No coordinate is queried, while outputs inhabit the infinite type ℕ.
example : zeroErrorComplexity (fun _ : Empty → Bool => (7 : ℕ)) = 0 := by
  refine le_antisymm (zeroErrorComplexity_le
    (RandomizedDecisionTree.computes_single (t := DecisionTree.leaf 7) (fun _ => rfl)
      le_rfl) ?_) zeroErrorComplexity_nonneg
  intro x
  simp

example (ν : StdSimplex ℝ (Empty → Bool)) :
    distributionalExpectedComplexity ν (fun _ => (7 : ℕ)) = 0 := by
  refine le_antisymm (distributionalExpectedComplexity_le
    (t := DecisionTree.leaf 7) (fun _ => rfl) (by simp)) ?_
  exact le_distributionalExpectedComplexity fun t _ => t.distributionalCost_nonneg ν

private def bitValue (x : Unit → Bool) : ℕ := if x () then 37 else 12
private def bitTree : DecisionTree Unit ℕ := .node () (.leaf 12) (.leaf 37)

private theorem bitTree_computes : bitTree.Computes bitValue := by
  intro x
  cases h : x () <;> simp [bitTree, bitValue, DecisionTree.eval_node, h]

private theorem bitValue_complexity : zeroErrorComplexity bitValue = 1 := by
  refine le_antisymm (zeroErrorComplexity_le
    (RandomizedDecisionTree.computes_single bitTree_computes le_rfl) ?_) ?_
  · intro x
    rw [RandomizedDecisionTree.expectedCost_single]
    simp [bitTree, DecisionTree.cost, DecisionTree.weightedCost_node]
  · apply one_le_zeroErrorComplexity
    exact ⟨fun _ => false, fun _ => true, by decide⟩

-- Obtain an optimal algorithm and a hard distribution at the concrete value 1.
example : ∃ (μ : RandomizedDecisionTree Unit ℕ) (ν : StdSimplex ℝ (Unit → Bool)),
    μ.Computes 0 bitValue ∧ (∀ x, μ.expectedCost x ≤ 1) ∧
      ∀ t : DecisionTree Unit ℕ, t.Computes bitValue → 1 ≤ t.distributionalCost ν := by
  simpa only [bitValue_complexity] using exists_optimal_expectedCost bitValue

example : (⨆ ν : StdSimplex ℝ (Unit → Bool),
    distributionalExpectedComplexity ν bitValue) = 1 :=
  (zeroErrorComplexity_eq_iSup_distributionalExpectedComplexity bitValue).symm.trans
    bitValue_complexity

-- Each distribution has an attained deterministic optimum, even with an infinite output type.
example (ν : StdSimplex ℝ (Unit → Bool)) : ∃ t : DecisionTree Unit ℕ,
    t.Computes bitValue ∧ t.distributionalCost ν = distributionalExpectedComplexity ν bitValue :=
  exists_computes_distributionalCost_eq ν bitValue

/-! ### Infinite row family `(n, n + 2)` and `(n + 2, n)` -/

/-- Infinite strategy family indexed by `Bool × ℕ` on two inputs `Bool`: row `(false, n)` has
costs `(n, n + 2)` and row `(true, n)` has costs `(n + 2, n)`. -/
private def infRowCost : Bool × ℕ → Bool → ℕ
  | (false, n), false => n
  | (false, n), true => n + 2
  | (true, n), false => n + 2
  | (true, n), true => n

private noncomputable def infRowMix : StdSimplex ℝ (Bool × ℕ) :=
  StdSimplex.duple (false, 0) (true, 0) (s := 1 / 2) (t := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)

private noncomputable def twoInputMix : StdSimplex ℝ Bool :=
  StdSimplex.duple false true (s := 1 / 2) (t := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)

-- Every pure row has worst-case cost at least 2.
example (a : Bool × ℕ) : ∃ x : Bool, 2 ≤ infRowCost a x := by
  rcases a with ⟨b, n⟩
  cases b
  · exact ⟨true, by simp [infRowCost]⟩
  · exact ⟨false, by simp [infRowCost]⟩

-- The minimax value of `infRowCost` is 1, strictly below the pure worst-case cost ≥ 2.
private theorem infRowCost_minimax_eq_one :
    (⨅ μ : StdSimplex ℝ (Bool × ℕ),
        ⨆ x : Bool, μ.weights.sum fun a w => w * (infRowCost a x : ℝ)) = 1 ∧
      (⨆ ν : StdSimplex ℝ Bool,
        ⨅ a : Bool × ℕ, ν.weights.sum fun x w => w * (infRowCost a x : ℝ)) = 1 := by
  have hμ : ∀ x : Bool, (infRowMix.weights.sum fun a w => w * (infRowCost a x : ℝ)) ≤ 1 := by
    intro x
    rw [infRowMix, StdSimplex.weights_duple,
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
    cases x <;> norm_num [infRowCost]
  have hν : ∀ a : Bool × ℕ,
      1 ≤ twoInputMix.weights.sum fun x w => w * (infRowCost a x : ℝ) := by
    rintro ⟨b, n⟩
    rw [twoInputMix, StdSimplex.weights_duple,
      Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
    cases b <;> simp only [infRowCost, Nat.cast_add, Nat.cast_ofNat] <;>
      linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨_, hmin, _, hmax⟩ := Probability.expectedCost_saddle_eq_minimax hμ hν
  exact ⟨hmin, hmax⟩

-- Any saddle triple on `infRowCost` has value 1 and forces both optimal distributions to mix
-- evenly between `(false, 0)`/`(true, 0)` and `false`/`true`.
example : ∃ (v : ℝ) (μ : StdSimplex ℝ (Bool × ℕ)) (ν : StdSimplex ℝ Bool),
    v = 1 ∧
      (∀ x : Bool, (μ.weights.sum fun a w => w * (infRowCost a x : ℝ)) ≤ v) ∧
      (∀ a : Bool × ℕ, v ≤ ν.weights.sum fun x w => w * (infRowCost a x : ℝ)) ∧
      μ.weights (false, 0) = 1 / 2 ∧ μ.weights (true, 0) = 1 / 2 ∧
      ν.weights false = 1 / 2 ∧ ν.weights true = 1 / 2 := by
  obtain ⟨v, μ, ν, hμ, hν⟩ := Probability.exists_expectedCost_saddle (K := ℝ) infRowCost
  obtain ⟨_, hmin, _, _⟩ := Probability.expectedCost_saddle_eq_minimax hμ hν
  have hv : v = 1 := hmin.symm.trans infRowCost_minimax_eq_one.1
  subst hv
  have hν_tot : ν.weights false + ν.weights true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using ν.total_of_fintype
  have hν_t : 1 ≤ ν.weights true * 2 := by
    have h := hν (false, 0)
    rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _, Fintype.sum_bool] at h
    simpa only [infRowCost, zero_add, Nat.cast_zero, Nat.cast_ofNat, mul_zero, add_zero] using h
  have hν_f : 1 ≤ ν.weights false * 2 := by
    have h := hν (true, 0)
    rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _, Fintype.sum_bool] at h
    simpa only [infRowCost, zero_add, Nat.cast_zero, Nat.cast_ofNat, mul_zero, zero_add] using h
  have hsum_add : (μ.weights.sum fun a w => w * (2 * (a.2 : ℝ) + 2)) ≤ 2 := by
    have hle := add_le_add (hμ false) (hμ true)
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib] at hle
    refine (le_of_eq ?_).trans (hle.trans_eq (by norm_num))
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases a with ⟨b, n⟩
    cases b <;> simp only [infRowCost, Nat.cast_add, Nat.cast_ofNat] <;> ring
  have hzero_n : (μ.weights.sum fun a w => w * (a.2 : ℝ)) = 0 := by
    have hsplit : (μ.weights.sum fun a w => w * (2 * (a.2 : ℝ) + 2)) =
        2 * (μ.weights.sum fun a w => w * (a.2 : ℝ)) + 2 := by
      simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, mul_left_comm (μ.weights _) 2]
      have htot : ∑ x ∈ μ.weights.support, μ.weights x = 1 := μ.total
      rw [htot, one_mul]
    have hnn : 0 ≤ μ.weights.sum fun a w => w * (a.2 : ℝ) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (μ.weights_nonneg a) (Nat.cast_nonneg _)
    linarith
  have hsupp : μ.weights.support ⊆ {(false, 0), (true, 0)} := by
    rintro ⟨b, n⟩ ha
    have hterm : μ.weights (b, n) * (n : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        mul_nonneg (μ.weights_nonneg x) (Nat.cast_nonneg _)).mp hzero_n (b, n) ha
    have hn0 : n = 0 := Nat.cast_eq_zero.mp <|
      (mul_eq_zero.mp hterm).resolve_left (Finsupp.mem_support_iff.mp ha)
    cases b <;> simp [hn0]
  have hpair_sum (g : Bool × ℕ → ℝ) :
      (μ.weights.sum fun a w => w * g a) =
        μ.weights (false, 0) * g (false, 0) + μ.weights (true, 0) * g (true, 0) := by
    rw [Finsupp.sum, Finset.sum_subset hsupp fun a _ ha => by
      simp [Finsupp.notMem_support_iff.mp ha], Finset.sum_pair (by decide)]
  have hμ_tot : μ.weights (false, 0) + μ.weights (true, 0) = 1 := by
    have h := hpair_sum fun _ => 1
    simp only [mul_one] at h
    exact h.symm.trans μ.total
  have hμ_f : μ.weights (true, 0) * 2 ≤ 1 := by
    simpa only [hpair_sum, infRowCost, zero_add, Nat.cast_zero, Nat.cast_ofNat, mul_zero] using
      hμ false
  have hμ_t : μ.weights (false, 0) * 2 ≤ 1 := by
    simpa only [hpair_sum, infRowCost, zero_add, Nat.cast_zero, Nat.cast_ofNat, mul_zero,
      add_zero] using hμ true
  exact ⟨1, μ, ν, rfl, hμ, hν, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Cell-probe `IndexedScheme.seqProbes` expected-cost Yao instance -/

private inductive FlipOp : Type where
  | set (b : Bool)
  | get
  deriving DecidableEq

private abbrev FlipResult : FlipOp → Type
  | .set _ => PUnit
  | .get => Bool

private def flipWorkload : Finset (List FlipOp) :=
  {[.set false, .get], [.set true, .get]}

private def flipGood (ops : List FlipOp) (tr : List (Sigma FlipResult)) : Prop :=
  ∀ b : Bool, ops = [.set b, .get] → tr = [⟨.set b, PUnit.unit⟩, ⟨.get, b⟩]

/-- Deterministic 1-cell `IndexedScheme` initialized to `initBit`: setting `initBit` takes `0`
probes, setting `!initBit` writes cell `0` (`1` probe), and `get` reads cell `0` (`1` probe). -/
private def flipScheme (initBit : Bool) :
    CellProbe.IndexedScheme FlipOp FlipResult 1 1 where
  init _ := if initBit then 1#1 else 0#1
  step _
    | .set b =>
        if b = initBit then pure PUnit.unit
        else CellProbe.ProbeTree.write 0 (if b then 1#1 else 0#1)
    | .get => (· == 1#1) <$> CellProbe.ProbeTree.read 0

private theorem flipScheme_good (initBit : Bool) :
    ∀ ops ∈ (flipWorkload : Set (List FlipOp)),
      flipGood ops ((flipScheme initBit).runSeq ops).1 := by
  intro ops _ b hb
  subst hb
  cases initBit <;> cases b <;> rfl

private theorem flipScheme_seqProbes (initBit : Bool) :
    (flipScheme initBit).seqProbes [.set false, .get] = (if initBit then 2 else 1) ∧
      (flipScheme initBit).seqProbes [.set true, .get] = (if initBit then 1 else 2) := by
  cases initBit <;> decide

/-- Any zero-error 1-cell `IndexedScheme` for `flipGood` incurs at least `3` total probes across
the two workload sequences (at least `1` probe on each `get` and at least `1` probe on one of the
two `set` operations). -/
private theorem flip_three_le_seqProbes_add
    (D : CellProbe.IndexedScheme FlipOp FlipResult 1 1)
    (hD : ∀ ops ∈ (flipWorkload : Set (List FlipOp)), flipGood ops (D.runSeq ops).1) :
    3 ≤ D.seqProbes [.set false, .get] + D.seqProbes [.set true, .get] := by
  have h0 : (D.runSeq [.set false, .get]).1 = [⟨.set false, PUnit.unit⟩, ⟨.get, false⟩] :=
    hD _ (by simp [flipWorkload]) false rfl
  have h1 : (D.runSeq [.set true, .get]).1 = [⟨.set true, PUnit.unit⟩, ⟨.get, true⟩] :=
    hD _ (by simp [flipWorkload]) true rfl
  have hget_ne : ((D.step 1 .get).run ((D.step 0 (.set false)).run D.init).2).1 ≠
      ((D.step 1 .get).run ((D.step 0 (.set true)).run D.init).2).1 := by
    intro heq
    have h0' : ((D.step 1 .get).run ((D.step 0 (.set false)).run D.init).2).1 = false := by
      simpa [CellProbe.IndexedScheme.runSeq, CellProbe.IndexedScheme.runInterval] using h0
    have h1' : ((D.step 1 .get).run ((D.step 0 (.set true)).run D.init).2).1 = true := by
      simpa [CellProbe.IndexedScheme.runSeq, CellProbe.IndexedScheme.runInterval] using h1
    rw [h0', h1'] at heq
    exact Bool.false_ne_true heq
  have hget_pos (m : CellProbe.Mem 1 1) : 1 ≤ (D.step 1 .get).probes m := by
    cases ht : D.step 1 .get with
    | pure r =>
      simp only [ht] at hget_ne
      exact absurd rfl hget_ne
    | liftBind q k =>
      cases q <;> simp [CellProbe.ProbeTree.probes]
  have hmem_of_zero (b : Bool) (hz : (D.step 0 (.set b)).probes D.init = 0) :
      ((D.step 0 (.set b)).run D.init).2 = D.init := by
    funext i
    exact (D.step 0 (.set b)).nextMem_eq_of_notMem_probedCells D.init fun hi => by
      have hle := (D.step 0 (.set b)).card_probedCells_le_probes D.init
      have hpos : 0 < ((D.step 0 (.set b)).probedCells D.init).card :=
        Finset.card_pos.mpr ⟨i, hi⟩
      omega
  have hset_pos :
      1 ≤ (D.step 0 (.set false)).probes D.init + (D.step 0 (.set true)).probes D.init := by
    by_contra hlt
    rw [hmem_of_zero false (by omega), hmem_of_zero true (by omega)] at hget_ne
    exact hget_ne rfl
  have hseq0 : D.seqProbes [.set false, .get] =
      (D.step 0 (.set false)).probes D.init +
        (D.step 1 .get).probes ((D.step 0 (.set false)).run D.init).2 := by
    simp [CellProbe.IndexedScheme.seqProbes, CellProbe.IndexedScheme.probesInterval]
  have hseq1 : D.seqProbes [.set true, .get] =
      (D.step 0 (.set true)).probes D.init +
        (D.step 1 .get).probes ((D.step 0 (.set true)).run D.init).2 := by
    simp [CellProbe.IndexedScheme.seqProbes, CellProbe.IndexedScheme.probesInterval]
  have hg0 := hget_pos ((D.step 0 (.set false)).run D.init).2
  have hg1 := hget_pos ((D.step 0 (.set true)).run D.init).2
  omega

-- Exercising `IndexedScheme.exists_expectedSeqProbes_saddle` on `flipWorkload`: the minimax
-- expected-probe saddle value is `3 / 2`, strictly below the deterministic worst case `≥ 2`.
example : ∃ (μ : StdSimplex ℝ (CellProbe.IndexedScheme FlipOp FlipResult 1 1))
    (ν : StdSimplex ℝ (List FlipOp)),
    (∀ D ∈ μ.weights.support, ∀ ops ∈ (flipWorkload : Set (List FlipOp)),
      flipGood ops (D.runSeq ops).1) ∧
    (∀ ops ∈ ν.weights.support, ops ∈ flipWorkload) ∧
    (∀ ops ∈ flipWorkload, (μ.weights.sum fun D p => p * (D.seqProbes ops : ℝ)) ≤ 3 / 2) ∧
    (∀ D : CellProbe.IndexedScheme FlipOp FlipResult 1 1,
      (∀ ops ∈ (flipWorkload : Set (List FlipOp)), flipGood ops (D.runSeq ops).1) →
      3 / 2 ≤ ν.weights.sum fun ops q => q * (D.seqProbes ops : ℝ)) := by
  obtain ⟨v, μ, ν, hμgood, hνsupp, hupper, hlower⟩ :=
    CellProbe.IndexedScheme.exists_expectedSeqProbes_saddle flipWorkload
      ⟨[.set false, .get], by simp [flipWorkload]⟩ (flipWorkload : Set (List FlipOp)) flipGood
      ⟨flipScheme false, flipScheme_good false⟩
  have hne : ([.set false, .get] : List FlipOp) ≠ [.set true, .get] := by decide
  have hv_le : v ≤ 3 / 2 := by
    have h0 := hlower (flipScheme false) (flipScheme_good false)
    have h1 := hlower (flipScheme true) (flipScheme_good true)
    have hνsum (f : List FlipOp → ℝ) :
        (ν.weights.sum fun ops q => q * f ops) =
          ν.weights [.set false, .get] * f [.set false, .get] +
            ν.weights [.set true, .get] * f [.set true, .get] := by
      rw [Finsupp.sum, Finset.sum_subset (fun ops hops => hνsupp ops hops) fun ops _ hops => by
        simp [Finsupp.notMem_support_iff.mp hops], flipWorkload, Finset.sum_pair hne]
    have hνtot : ν.weights [.set false, .get] + ν.weights [.set true, .get] = 1 := by
      have h := hνsum fun _ => 1
      simp only [mul_one] at h
      exact h.symm.trans ν.total
    rw [hνsum, (flipScheme_seqProbes false).1, (flipScheme_seqProbes false).2] at h0
    rw [hνsum, (flipScheme_seqProbes true).1, (flipScheme_seqProbes true).2] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat] at h0 h1
    linarith
  have hv_ge : 3 / 2 ≤ v := by
    have hle := add_le_add
      (hupper [.set false, .get] (by simp [flipWorkload]))
      (hupper [.set true, .get] (by simp [flipWorkload]))
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib] at hle
    have h3 : (3 : ℝ) ≤ ∑ D ∈ μ.weights.support,
        (μ.weights D * (D.seqProbes [.set false, .get] : ℝ) +
          μ.weights D * (D.seqProbes [.set true, .get] : ℝ)) := by
      calc (3 : ℝ) = ∑ D ∈ μ.weights.support, μ.weights D * 3 := by
            rw [← Finset.sum_mul, show ∑ D ∈ μ.weights.support, μ.weights D = 1 from μ.total,
              one_mul]
        _ ≤ _ := Finset.sum_le_sum fun D hD => by
            rw [← mul_add, ← Nat.cast_add]
            exact mul_le_mul_of_nonneg_left
              (by exact_mod_cast flip_three_le_seqProbes_add D (hμgood D hD)) (μ.weights_nonneg D)
    linarith
  have hv : v = 3 / 2 := le_antisymm hv_le hv_ge
  subst hv
  exact ⟨μ, ν, hμgood, hνsupp, hupper, hlower⟩
