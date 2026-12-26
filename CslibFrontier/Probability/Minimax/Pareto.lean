/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Foundations.Order.WellQuasiOrdersHigmanLemmaAndKruskalTreeTheorem
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.Minimax.Value

/-!
# Expected-cost minimax via finite Pareto bases

For a finite input space `X` and an arbitrary nonempty strategy family `A` with natural-valued
costs `c : A → X → ℕ`, pointwise domination on `X → ℕ` is a well-quasi-order by Dickson's lemma
(`WellQuasiOrdered.pi`). Applying the finite upper-basis theorem
(`Cslib.Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_iff_finiteUpperBases`) to the upward
closure of the cost profiles produces a finite nonempty Pareto basis `B : Finset A` that pointwise
dominates every strategy in `A` (`exists_paretoBasis`), without any uniform cost bound or
enumeration of `A`.

Restricting to `B × X` yields a finite zero-sum game whose value and optimal strategies exist over
every linearly ordered field (`exists_isMinimaxValue`, [vonNeumann1928]). Pushing the row simplex
forward along `B → A` and extending the column bound to all of `A` by pointwise domination yields:

* a saddle triple `(v, μ, ν)` (`exists_expectedCost_saddle`) over any linearly ordered field `K`;
* deterministic minimum attainment for every fixed finitely supported input law
  (`exists_min_expectedCost`), without assuming `X` is finite;
* equality and attainment of the minimax inf-sup and maximin sup-inf over `ℝ`
  (`expectedCost_saddle_eq_minimax`, `iInf_iSup_expectedCost_eq_iSup_iInf`), abstracting the
  model-independent core of expected-cost Yao's minimax principle [Yao1977].

## Main results

* `Cslib.Probability.exists_paretoBasis`: every natural-valued cost family on a finite input space
  has a finite nonempty Pareto basis.
* `Cslib.Probability.exists_min_expectedCost`: every fixed finitely supported input law admits a
  deterministic minimizer.
* `Cslib.Probability.exists_expectedCost_saddle`: expected-cost saddle triple for infinite
  strategy families over any linearly ordered field.
* `Cslib.Probability.expectedCost_saddle_eq_minimax`: any real saddle triple attains both the
  minimax infimum and the maximin supremum at the saddle value.
* `Cslib.Probability.iInf_iSup_expectedCost_eq_iSup_iInf`: minimax equality for natural-valued
  expected costs over infinite strategy families.

## References

* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
* [J. von Neumann, *Zur Theorie der Gesellschaftsspiele*][vonNeumann1928]
-/

public section

namespace Cslib.Probability

open Convexity Finset

/-- **Finite Pareto basis** for natural-valued cost profiles on a finite input space `X`:
for any nonempty strategy family `A` and cost matrix `c : A → X → ℕ`, some finite nonempty
subfamily `B : Finset A` pointwise dominates every strategy in `A`. -/
theorem exists_paretoBasis {A X : Type*} [Finite X] [Nonempty A] (c : A → X → ℕ) :
    ∃ B : Finset A, B.Nonempty ∧ ∀ a : A, ∃ b ∈ B, ∀ x : X, c b x ≤ c a x := by
  classical
  let le : (X → ℕ) → (X → ℕ) → Prop := fun p q => ∀ x, p x ≤ q x
  have hpre : IsPreorder (X → ℕ) le :=
    { refl := fun _ _ => le_rfl
      trans := fun _ _ _ h₁ h₂ x => (h₁ x).trans (h₂ x) }
  have hwqo : WellQuasiOrdered le :=
    WellQuasiOrdered.pi fun _ => wellQuasiOrdered_le
  let U : Set (X → ℕ) := {p | ∃ a : A, le (c a) p}
  have hU : Order.WellQuasiOrdersAndKruskalTree.IsUpwardClosedSet le U :=
    fun _ _ ⟨a, ha⟩ hpq => ⟨a, fun x => (ha x).trans (hpq x)⟩
  obtain ⟨G, hGU, hGgen⟩ :=
    (Order.WellQuasiOrdersAndKruskalTree.wellQuasiOrdered_iff_finiteUpperBases.mp hwqo) U hU
  let B : Finset A := G.attach.image fun g => (hGU g.property).choose
  have hdom : ∀ a : A, ∃ b ∈ B, ∀ x : X, c b x ≤ c a x := fun a => by
    obtain ⟨g, hg, hga⟩ := (hGgen (c a)).mp ⟨a, fun _ => le_rfl⟩
    exact ⟨(hGU hg).choose, Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach G ⟨g, hg⟩, rfl⟩,
      fun x => ((hGU hg).choose_spec x).trans (hga x)⟩
  obtain ⟨b₀, hb₀, _⟩ := hdom (Classical.arbitrary A)
  exact ⟨B, ⟨b₀, hb₀⟩, hdom⟩

/-- **Deterministic minimum attainment**: for any nonempty strategy family `A`, natural-valued cost
`c : A → X → ℕ`, and finitely supported input law `ν : StdSimplex K X`, some deterministic strategy
minimizes expected cost under `ν`. Finiteness of `X` is unnecessary because `ν` has finite
support. -/
theorem exists_min_expectedCost {K A X : Type*} [Semiring K] [LinearOrder K]
    [IsOrderedRing K] [Nonempty A] (c : A → X → ℕ) (ν : StdSimplex K X) :
    ∃ a : A, ∀ a' : A,
      (ν.weights.sum fun x w => w * (c a x : K)) ≤
        ν.weights.sum fun x w => w * (c a' x : K) := by
  obtain ⟨B, hBne, hB⟩ :=
    exists_paretoBasis (X := {x // x ∈ ν.weights.support}) fun a x => c a x.val
  obtain ⟨a, _, ha⟩ :=
    Finset.exists_min_image B (fun b => ν.weights.sum fun x w => w * (c b x : K)) hBne
  refine ⟨a, fun a' => ?_⟩
  obtain ⟨b, hbB, hba'⟩ := hB a'
  exact (ha b hbB).trans <| Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (Nat.mono_cast (hba' ⟨x, hx⟩)) (ν.weights_nonneg x)

/-- **Expected-cost minimax saddle theorem for infinite strategy families**: on a finite nonempty
input space `X` and any nonempty strategy family `A` with natural-valued cost `c : A → X → ℕ`,
over any linearly ordered field `K` there exist a saddle value `v : K`, a finitely supported
strategy mixture `μ : StdSimplex K A`, and an input distribution `ν : StdSimplex K X` such that
`μ` incurs expected cost at most `v` on every input and every strategy incurs expected cost at
least `v` under `ν`. No uniform cost bound or enumeration of `A` is assumed. -/
theorem exists_expectedCost_saddle {K A X : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite X] [Nonempty X] [Nonempty A] (c : A → X → ℕ) :
    ∃ (v : K) (μ : StdSimplex K A) (ν : StdSimplex K X),
      (∀ x : X, (μ.weights.sum fun a w => w * (c a x : K)) ≤ v) ∧
        ∀ a : A, v ≤ ν.weights.sum fun x w => w * (c a x : K) := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨B, hBne, hB⟩ := exists_paretoBasis c
  have : Nonempty B := hBne.to_subtype
  obtain ⟨v, ⟨p, hp⟩, q, hq⟩ :=
    exists_isMinimaxValue (fun (b : B) (x : X) => (c b.val x : K))
  refine ⟨v, StdSimplex.map Subtype.val p, q, fun x => ?_, fun a => ?_⟩
  · rw [StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
      Finsupp.sum_fintype _ _ fun _ => zero_mul _]
    exact hp x
  · obtain ⟨b, hb, hba⟩ := hB a
    rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _]
    exact (hq ⟨b, hb⟩).trans <| Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hba x)) (q.weights_nonneg x)

/-- Weak duality between any strategy mixture `μ` and any input distribution `ν`: the infimum
deterministic expected cost under `ν` is at most the worst-input expected cost of `μ`. -/
private theorem iInf_expectedCost_le_iSup_expectedCost {A X : Type*} [Finite X]
    (c : A → X → ℕ) (μ : StdSimplex ℝ A) (ν : StdSimplex ℝ X) :
    (⨅ a : A, ν.weights.sum fun x w => w * (c a x : ℝ)) ≤
      ⨆ x : X, μ.weights.sum fun a w => w * (c a x : ℝ) := by
  have : Nonempty A := ⟨μ.support_weights_nonempty.choose⟩
  have hbddX : BddAbove (Set.range fun x : X => μ.weights.sum fun a w => w * (c a x : ℝ)) :=
    (Set.finite_range _).bddAbove
  have hbddA : BddBelow (Set.range fun a : A => ν.weights.sum fun x w => w * (c a x : ℝ)) :=
    ⟨0, Set.forall_mem_range.mpr fun a =>
      Finset.sum_nonneg fun x _ => mul_nonneg (ν.weights_nonneg x) (Nat.cast_nonneg _)⟩
  obtain ⟨a, _, ha⟩ := exists_mem_support_expectedLoss_le (fun a x => (c a x : ℝ)) μ ν
    (c := ⨆ x : X, μ.weights.sum fun a w => w * (c a x : ℝ)) fun x _ => le_ciSup hbddX x
  exact (ciInf_le hbddA a).trans ha

/-- Any real saddle triple `(v, μ, ν)` identifies `v` with both the attained minimum worst-input
expected cost and the attained maximum distributional minimum. -/
theorem expectedCost_saddle_eq_minimax {A X : Type*} [Finite X]
    {c : A → X → ℕ} {v : ℝ} {μ : StdSimplex ℝ A} {ν : StdSimplex ℝ X}
    (hμ : ∀ x : X, (μ.weights.sum fun a w => w * (c a x : ℝ)) ≤ v)
    (hν : ∀ a : A, v ≤ ν.weights.sum fun x w => w * (c a x : ℝ)) :
    (⨆ x : X, μ.weights.sum fun a w => w * (c a x : ℝ)) = v ∧
      (⨅ μ' : StdSimplex ℝ A, ⨆ x : X, μ'.weights.sum fun a w => w * (c a x : ℝ)) = v ∧
      (⨅ a : A, ν.weights.sum fun x w => w * (c a x : ℝ)) = v ∧
      (⨆ ν' : StdSimplex ℝ X, ⨅ a : A, ν'.weights.sum fun x w => w * (c a x : ℝ)) = v := by
  have : Nonempty A := ⟨μ.support_weights_nonempty.choose⟩
  have : Nonempty X := ⟨ν.support_weights_nonempty.choose⟩
  have : Nonempty (StdSimplex ℝ A) := ⟨μ⟩
  have : Nonempty (StdSimplex ℝ X) := ⟨ν⟩
  have hsup_le : (⨆ x : X, μ.weights.sum fun a w => w * (c a x : ℝ)) ≤ v := ciSup_le hμ
  have hle_inf : v ≤ ⨅ a : A, ν.weights.sum fun x w => w * (c a x : ℝ) := le_ciInf hν
  have hweak := iInf_expectedCost_le_iSup_expectedCost c μ ν
  have hsup_eq : (⨆ x : X, μ.weights.sum fun a w => w * (c a x : ℝ)) = v :=
    le_antisymm hsup_le (hle_inf.trans hweak)
  have hinf_eq : (⨅ a : A, ν.weights.sum fun x w => w * (c a x : ℝ)) = v :=
    le_antisymm (hweak.trans hsup_le) hle_inf
  have hmin_eq :
      (⨅ μ' : StdSimplex ℝ A, ⨆ x : X, μ'.weights.sum fun a w => w * (c a x : ℝ)) = v :=
    le_antisymm
      ((ciInf_le ⟨v, Set.forall_mem_range.mpr fun μ' =>
        hle_inf.trans (iInf_expectedCost_le_iSup_expectedCost c μ' ν)⟩ μ).trans_eq hsup_eq)
      (le_ciInf fun μ' => hle_inf.trans (iInf_expectedCost_le_iSup_expectedCost c μ' ν))
  have hmax_eq :
      (⨆ ν' : StdSimplex ℝ X, ⨅ a : A, ν'.weights.sum fun x w => w * (c a x : ℝ)) = v :=
    le_antisymm
      (ciSup_le fun ν' => (iInf_expectedCost_le_iSup_expectedCost c μ ν').trans hsup_le)
      (hinf_eq.symm.trans_le (le_ciSup ⟨v, Set.forall_mem_range.mpr fun ν' =>
        (iInf_expectedCost_le_iSup_expectedCost c μ ν').trans hsup_le⟩ ν))
  exact ⟨hsup_eq, hmin_eq, hinf_eq, hmax_eq⟩

/-- **Expected-cost minimax equality for infinite strategy families**: on a finite nonempty input
space `X` and any nonempty strategy family `A` with natural-valued cost `c : A → X → ℕ`, the
minimum worst-input expected cost over finitely supported strategy mixtures equals the maximum
distributional minimum over input distributions. Both extrema are attained via
`exists_expectedCost_saddle` and `expectedCost_saddle_eq_minimax`. -/
theorem iInf_iSup_expectedCost_eq_iSup_iInf {A X : Type*} [Finite X] [Nonempty X] [Nonempty A]
    (c : A → X → ℕ) :
    (⨅ μ : StdSimplex ℝ A, ⨆ x : X, μ.weights.sum fun a w => w * (c a x : ℝ)) =
      ⨆ ν : StdSimplex ℝ X, ⨅ a : A, ν.weights.sum fun x w => w * (c a x : ℝ) := by
  obtain ⟨_, _, _, hμ, hν⟩ := exists_expectedCost_saddle (K := ℝ) c
  obtain ⟨_, hmin, _, hmax⟩ := expectedCost_saddle_eq_minimax hμ hν
  exact hmin.trans hmax.symm

end Cslib.Probability
