/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Single-Slot Heterogeneous Multi-Session Simulator Lifting and Steady Composition

Generic single-slot (`0` of `m + 1`) simulator lifting, strict-PPT certification, and
`SSP.parFinDep` composition infrastructure in this library's fixed-`n`, static-corruption,
pull-based word-port UC model (#1212; unresolved scope tracked under #1212 / #5293 / #10521;
no equivalence with interactive Turing machine UC [Canetti2020] is claimed).

## Main definitions

* `Cslib.Crypto.Protocols.UC.singleSlotPort`, `singleSlotProto`: dependent `Fin (m + 1)`
  combinators placing slot `0` atop a `Fin m` tail family.
* `Cslib.Crypto.Protocols.UC.singleSlotSub0ReplyBack`, `singleSlotLiftSub0`, `hetNon0Reply`,
  `singleSlotSim`, `singleSlotSimFamily`: single-slot simulator lifting session `0` via `S₀`.
* `Cslib.Crypto.Protocols.UC.singleSlotSub0ReplyWord`, `singleSlotSub0PortMap`: slot-`0` reply
  word encoder and `WordInterface.PortMap` into `WordPort.hetMultiNet`.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.singleSlotSim`: strict-PPT `singleSlotSim` wrapper.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_composeHetFamily_singleSlotSim_eq`: `singleSlotSim` vs
  `hetMultiHybridSim (singleSlotSimFamily S₀)` execution equivalence.
* `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_singleSlot_le`,
  `Cslib.Crypto.Protocols.UC.negligible_advantage_composeHetFamily_singleSlot_of_isPPT`:
  concrete and asymptotic strict-PPT UC lifting when replacing session `0` (`π₀ ⇝ φ₀`).
* `Cslib.Crypto.Protocols.UC.singleSlot_decodeReply_sum_hetMultiNet`,
  `Cslib.Crypto.Protocols.UC.singleSlot_decodeQuery_sum_hetMultiNet`,
  `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.singleSlotSim`: `WordPort.hetMultiNet` decoding and
  `Adversary.IsPPT` preservation for `singleSlotSim`.
* `Cslib.Crypto.Protocols.UC.lowerWith_empty_eq_zero`,
  `Cslib.Crypto.Protocols.UC.length_encPPTParam_zeroReply`,
  `Cslib.Crypto.Protocols.UC.PPTCertificate.preserve_zeroReplyBound_poly`,
  `Cslib.Crypto.Protocols.UC.parFinDep_singleSlot_isPPT_comp`,
  `Cslib.Crypto.Protocols.UC.hetSessionRouter_singleSlot_isPPT_comp`: zero-reply growth and
  steady `SSP.parFinDep` / `hetSessionRouter` composition.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Part A: Single-slot simulator and exact execution lifting -/

section SingleSlotSim

variable {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut : Fin (m + 1) → Type}
  {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}

/-- Lift a slot-`0` word port and a `Fin m` tail port family to a dependent `Fin (m + 1)` family. -/
@[expose] def singleSlotPort {NQ₀ NR₀ : Type} (back₀ : WordPort NQ₀ NR₀)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)) :
    (j : Fin (m + 1)) → WordPort (Fin.cases (motive := fun _ => Type) NQ₀ TailNQ j)
      (Fin.cases (motive := fun _ => Type) NR₀ TailNR j) :=
  Fin.cases (motive := _) back₀ tailBack

/-- Lift a slot-`0` protocol and a `Fin m` tail protocol family to `Fin (m + 1)`. -/
@[expose] def singleSlotProto {NQ₀ NR₀ : Type}
    (π₀ : Protocol n (SubIn 0) (SubOut 0) NQ₀ NR₀)
    (tail : (e : Fin m) → Protocol n (SubIn e.succ) (SubOut e.succ) (TailNQ e) (TailNR e)) :
    (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j)
      (Fin.cases (motive := fun _ => Type) NQ₀ TailNQ j)
      (Fin.cases (motive := fun _ => Type) NR₀ TailNR j) :=
  Fin.cases (motive := _) π₀ tail

/-- Extract a session-`0` backdoor reply from a composed `HetMultiNetQ (m + 1)` reply. -/
@[expose] def singleSlotSub0ReplyBack :
    RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) ×
          RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i))) →
      RoutedNetR (SubOut 0) NR₂₀
  | .inr (.inr ⟨j, r⟩) =>
      if hj : j = 0 then
        cast (congrArg (fun i => RoutedNetR (SubOut i)
          (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i)) hj) r
      else .inl none
  | _ => .inl none

/-- Lift a session-`0` simulator query computation to the composed heterogeneous network. -/
@[expose] def singleSlotLiftSub0 {α : Type}
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)) α) :
    ProbOracleComp
      (netSpec
        (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
          RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₂₀ TailNQ j)))
        (RoutedNetR Out
          (NetR ⊕ ((i : Fin (m + 1)) ×
            RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i)))))
      α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => OracleComp.query (.inl k))
      fun q => (singleSlotSub0ReplyBack (Out := Out) (NetR := NetR) (SubOut := SubOut)
          (NR₂₀ := NR₂₀) (TailNR := TailNR)) <$>
        ProbOracleComp.query (.inr (.sub 0 q)))
    prog

/-- Extract a tail (`e.succ`) subroutine reply from a composed `HetMultiNetQ (m + 1)` reply,
falling back to `.inr (.inr ⟨e.succ, .inl none⟩)` on unexpected shapes or index mismatches. -/
@[expose] def hetNon0Reply (e : Fin m) :
    RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) ×
        RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i))) →
      RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) ×
        RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR i)))
  | .inr (.inr ⟨j, r⟩) =>
      if hj : j = e.succ then
        .inr (.inr ⟨e.succ, cast ((congrArg (fun i => RoutedNetR (SubOut i)
          (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i)) hj).trans rfl) r⟩)
      else .inr (.inr ⟨e.succ, .inl none⟩)
  | _ => .inr (.inr ⟨e.succ, .inl none⟩)

/-- Composed single-slot simulator replacing only session `0` via `S₀`, forwarding outer and
`j = e.succ` subroutine queries identically. -/
@[expose] def singleSlotSim (In Out NetQ NetR : Type)
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)) :
    Adversary n
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j)))
      (RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) ×
          RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR i))))
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₂₀ TailNQ j)))
      (RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) ×
          RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR i)))) :=
  fun κ C =>
    { State := (S₀ κ C).State
      init := (S₀ κ C).init
      handle := fun q s => match q with
        | .inl p => (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inl p)
        | .inr (.outer nq) =>
            (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inr (.outer nq))
        | .inr (.sub j sq) => Fin.cases (motive := fun j => RoutedNetQ n (SubIn j)
            (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j) → _)
          (fun q₀ => singleSlotLiftSub0 ((fun x => (Sum.inr (Sum.inr ⟨(0 : Fin (m + 1)), x.1⟩),
            x.2)) <$> ((S₀ κ C).handle q₀).run s)) (fun e qₑ => (fun r => (hetNon0Reply
              (NR₁₀ := NR₁₀) e r, s)) <$> ProbOracleComp.query (.inr (.sub e.succ qₑ))) j sq }

/-- Heterogeneous simulator family placing `S₀` at session `0` and `dummyAdversary` at every
tail session `e.succ`. -/
@[expose] def singleSlotSimFamily
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)) :
    (j : Fin (m + 1)) → Adversary n
      (RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j))
      (RoutedNetR (SubOut j) (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR j))
      (RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₂₀ TailNQ j))
      (RoutedNetR (SubOut j) (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR j)) :=
  Fin.cases (motive := _) S₀ fun _ => dummyAdversary n _ _

private abbrev SSFinNQ {m : ℕ} (NQ₀ : Type) (TailNQ : Fin m → Type) (j : Fin (m + 1)) :=
  Fin.cases (motive := fun _ => Type) NQ₀ TailNQ j

private abbrev SSFinNR {m : ℕ} (NR₀ : Type) (TailNR : Fin m → Type) (j : Fin (m + 1)) :=
  Fin.cases (motive := fun _ => Type) NR₀ TailNR j

private abbrev HNQ (m n : ℕ) (SubIn : Fin (m + 1) → Type) (NQ₀ : Type) (TailNQ : Fin m → Type)
    (j : Fin (m + 1)) :=
  RoutedNetQ n (SubIn j) (SSFinNQ NQ₀ TailNQ j)

private abbrev HNR (m _n : ℕ) (SubOut : Fin (m + 1) → Type) (NR₀ : Type) (TailNR : Fin m → Type)
    (j : Fin (m + 1)) :=
  RoutedNetR (SubOut j) (SSFinNR NR₀ TailNR j)

private abbrev SSAdversary (n : ℕ) (SubIn0 SubOut0 NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type) :=
  Adversary n (RoutedNetQ n SubIn0 NQ₁₀) (RoutedNetR SubOut0 NR₁₀)
    (RoutedNetQ n SubIn0 NQ₂₀) (RoutedNetR SubOut0 NR₂₀)

private theorem singleSlotSim_handle_inl {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀)
    (κ : ℕ) (C : Finset (Fin n)) (p : Fin n × In)
    (s : (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ κ C).State) :
    ((singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ κ C).handle
        (.inl p)).run s =
      (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inl p) := rfl

private theorem singleSlotSim_handle_outer {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀)
    (κ : ℕ) (C : Finset (Fin n)) (nq : NetQ)
    (s : (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ κ C).State) :
    ((singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ κ C).handle
        (.inr (.outer nq))).run s =
      (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inr (.outer nq)) := rfl

private theorem singleSlotSim_handle_sub0 {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (κ : ℕ) (C : Finset (Fin n))
    (q₀ : HNQ m n SubIn NQ₁₀ TailNQ 0)
    (s : (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ κ C).State) :
    ((singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ κ C).handle
        (.inr (.sub 0 q₀))).run s =
      singleSlotLiftSub0 ((fun x => (Sum.inr (Sum.inr ⟨(0 : Fin (m + 1)), x.1⟩), x.2)) <$>
        ((S₀ κ C).handle (q₀ : RoutedNetQ n (SubIn 0) NQ₁₀)).run s) := rfl

private theorem singleSlotSim_handle_succ {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀)
    (κ : ℕ) (C : Finset (Fin n)) (e : Fin m) (qₑ : HNQ m n SubIn NQ₁₀ TailNQ e.succ)
    (s : (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ κ C).State) :
    ((singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ κ C).handle
        (.inr (.sub e.succ qₑ))).run s =
      (fun r => (hetNon0Reply (NR₁₀ := NR₁₀) e r, s)) <$>
        ProbOracleComp.query (.inr (.sub e.succ qₑ)) := rfl

private theorem singleSlotLiftSub0_map {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    {α β : Type} (f : α → β)
    (p : ProbOracleComp (netSpec (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)) α) :
    (singleSlotLiftSub0 (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (TailNQ := TailNQ) (TailNR := TailNR) (f <$> p)) =
      f <$> singleSlotLiftSub0 p :=
  OracleComp.interpret_map _ f p

private theorem liftNet_map {n' : ℕ} {In' Out' NQ NR α β : Type} (f : α → β)
    (p : ProbOracleComp (netSpec NQ NR) α) :
    liftNet (n := n') (In := In') (Out := Out') (f <$> p) =
      f <$> liftNet (n := n') (In := In') (Out := Out') p := by
  dsimp only [liftNet, Machine.liftRightProgram]
  exact OracleComp.interpret_map _ f p

private theorem liftNet_query {n' : ℕ} {In' Out' NQ NR : Type} (q : NQ) :
    liftNet (n := n') (In := In') (Out := Out') (ProbOracleComp.query (spec := netSpec NQ NR) q) =
      ProbOracleComp.query (spec := protocolSpec n' In' Out' NQ NR) (.inr q) := by
  dsimp only [liftNet, Machine.liftRightProgram, ProbOracleComp.query]
  rw [OracleComp.interpret_query]

private theorem runFrom_liftNet_map {n' : ℕ} {In' Out' NQ NR α β : Type}
    (M : Machine OracleSpec.empty (protocolSpec n' In' Out' NQ NR))
    (f : α → β) (p : ProbOracleComp (netSpec NQ NR) α) (s : M.State) :
    M.runFrom (liftNet (n := n') (In := In') (Out := Out') (f <$> p)) s =
      (fun y => (f y.1, y.2)) <$>
        M.runFrom (liftNet (n := n') (In := In') (Out := Out') p) s := by
  rw [liftNet_map, Machine.runFrom_map]
  rfl

private theorem runFrom_liftNet_map_query {n' : ℕ} {In' Out' NQ NR α : Type}
    (M : Machine OracleSpec.empty (protocolSpec n' In' Out' NQ NR))
    (f : NR → α) (q : NQ) (s : M.State) :
    M.runFrom (liftNet (n := n') (In := In') (Out := Out')
      (f <$> ProbOracleComp.query (spec := netSpec NQ NR) q)) s =
      (fun y => (f y.1, y.2)) <$> (M.handle (.inr q)).run s := by
  rw [runFrom_liftNet_map, liftNet_query, Machine.runFrom_query]

private theorem pi_map_eq {k : ℕ} {α β : Fin k → Type} (f : ∀ i, α i → β i)
    (p : ∀ i, ProbComp (α i)) :
    Cslib.OracleComp.pi (fun i => f i <$> p i) =
      (fun a i => f i (a i)) <$> Cslib.OracleComp.pi p := by
  induction k with
  | zero =>
    rw [Cslib.OracleComp.pi_zero, Cslib.OracleComp.pi_zero, map_pure]
    exact congrArg pure (funext fun i => i.elim0)
  | succ k ih =>
    rw [Cslib.OracleComp.pi_succ, Cslib.OracleComp.pi_succ, bind_map_left,
      ih (fun i => f i.succ) (fun i => p i.succ)]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact bind_congr fun _ => bind_congr fun _ =>
      congrArg pure (funext fun i => by cases i using Fin.cases <;> rfl)

private abbrev SSExecSt {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (j : Fin (m + 1)) : Type :=
  (execMachine (φ j) (singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀ j)
    κ C).State

private abbrev singleSlotRepSub {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (sA : (S₀ κ C).State) (sφ : (j : Fin (m + 1)) → (corruptRouter C (φ j κ C)).State) :
    (Cslib.Crypto.Protocols.SSP.parFinDep fun j =>
      execMachine (φ j) (singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀ j)
        κ C).State := fun j =>
  Fin.cases (motive := fun j => SSExecSt φ S₀ C κ j)
    (sA, sφ 0) (fun e => (PUnit.unit, sφ e.succ)) j

private theorem singleSlotRepSub_update_zero {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (sA s₀ : (S₀ κ C).State) (sφ : (j : Fin (m + 1)) → (corruptRouter C (φ j κ C)).State)
    (t₀ : (corruptRouter C (φ 0 κ C)).State) :
    (singleSlotRepSub (NQ₁₀ := NQ₁₀) (NR₁₀ := NR₁₀) (TailNQ := TailNQ) (TailNR := TailNR)
        φ S₀ C κ s₀ (Function.update sφ 0 t₀) : ∀ j, SSExecSt φ S₀ C κ j) =
      Function.update (singleSlotRepSub (NQ₁₀ := NQ₁₀) (NR₁₀ := NR₁₀)
        (TailNQ := TailNQ) (TailNR := TailNR) φ S₀ C κ sA sφ : ∀ j, SSExecSt φ S₀ C κ j)
        0 ((s₀, t₀) : SSExecSt φ S₀ C κ 0) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    exact (congrArg (fun t => ((s₀, t) : SSExecSt φ S₀ C κ 0))
      (Function.update_self 0 t₀ sφ)).trans
      (Function.update_self 0 _ (singleSlotRepSub φ S₀ C κ sA sφ : ∀ j, SSExecSt φ S₀ C κ j)).symm
  | succ e' =>
    exact (congrArg (fun t => ((PUnit.unit, t) : SSExecSt φ S₀ C κ e'.succ))
      (Function.update_of_ne (Fin.succ_ne_zero e') t₀ sφ)).trans
      (Function.update_of_ne (Fin.succ_ne_zero e') _
        (singleSlotRepSub φ S₀ C κ sA sφ : ∀ j, SSExecSt φ S₀ C κ j)).symm

private theorem singleSlotRepSub_update_succ {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (sA : (S₀ κ C).State) (sφ : (j : Fin (m + 1)) → (corruptRouter C (φ j κ C)).State)
    (e : Fin m) (tₑ : (corruptRouter C (φ e.succ κ C)).State) :
    (singleSlotRepSub (NQ₁₀ := NQ₁₀) (NR₁₀ := NR₁₀) (TailNQ := TailNQ) (TailNR := TailNR)
        φ S₀ C κ sA (Function.update sφ e.succ tₑ) : ∀ j, SSExecSt φ S₀ C κ j) =
      Function.update (singleSlotRepSub (NQ₁₀ := NQ₁₀) (NR₁₀ := NR₁₀)
        (TailNQ := TailNQ) (TailNR := TailNR) φ S₀ C κ sA sφ : ∀ j, SSExecSt φ S₀ C κ j)
        e.succ ((PUnit.unit, tₑ) : SSExecSt φ S₀ C κ e.succ) := by
  let rhs : ∀ j, SSExecSt φ S₀ C κ j := singleSlotRepSub φ S₀ C κ sA sφ
  funext k
  cases k using Fin.cases with
  | zero =>
    exact (congrArg (fun t => ((sA, t) : SSExecSt φ S₀ C κ 0))
      (Function.update_of_ne (Fin.succ_ne_zero e).symm tₑ sφ)).trans
      (Function.update_of_ne (Fin.succ_ne_zero e).symm _ rhs).symm
  | succ e' =>
    by_cases h : e'.succ = e.succ
    · rw [h]
      exact (congrArg (fun t => ((PUnit.unit, t) : SSExecSt φ S₀ C κ e.succ))
        (Function.update_self e.succ tₑ sφ)).trans (Function.update_self e.succ _ rhs).symm
    · exact (congrArg (fun t => ((PUnit.unit, t) : SSExecSt φ S₀ C κ e'.succ))
        (Function.update_of_ne h tₑ sφ)).trans (Function.update_of_ne h _ rhs).symm

private theorem pkgMultiHybridWrap_handle_sub
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    {NQ₀ NR₀ : Type} {TailNQ TailNR : Fin m → Type} (κ : ℕ) (C : Finset (Fin n))
    (j : Fin (m + 1)) (sq : HNQ m n SubIn NQ₀ TailNQ j) (sρ : (ρ κ C).State) :
    ((pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₀ TailNQ) (NR := HNR m n SubOut NR₀ TailNR)
        (hetReplyPkg (m + 1) SubOut (SSFinNR NR₀ TailNR)).inj (ρ κ C)).handle
        (.inr (.sub j sq))).run sρ =
      (fun r => ((Sum.inr (⟨j, r⟩ : (i : Fin (m + 1)) × HNR m n SubOut NR₀ TailNR i) :
          NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₀ TailNR i)), sρ)) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut
          (HNQ m n SubIn NQ₀ TailNQ) (HNR m n SubOut NR₀ TailNR)) ⟨j, .inr sq⟩ := by
  dsimp only [pkgMultiHybridWrap, hetReplyPkg]
  rw [StateT.run_lift, bind_pure_comp]
  rfl

private theorem runFrom_liftHetMultiParty_rep {α : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type}
    {TailNQ TailNR : Fin m → Type}
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (prog : ProbOracleComp (hetMultiPartySpec (m + 1) n SubIn SubOut) α)
    (sA : (S₀ κ C).State) (sφ : (hetSessionRouter C fun j => φ j κ C).State) :
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    let repSub := singleSlotRepSub (NQ₁₀ := NQ₁₀) (NR₁₀ := NR₁₀)
      (TailNQ := TailNQ) (TailNR := TailNR) φ S₀ C κ sA
    (fun p => (p.1, repSub p.2)) <$>
        (hetSessionRouter C fun j => φ j κ C).runFrom (liftHetMultiParty prog) sφ =
      (Cslib.Crypto.Protocols.SSP.parFinDep fun j =>
          execMachine (φ j) (Sfam j) κ C).runFrom (liftHetMultiParty prog) (repSub sφ) := by
  intro Sfam repSub
  let LA := fun j => liftAdversary (n := n) (In := SubIn j) (Out := SubOut j) (Sfam j κ C)
  let fst : ∀ j, (LA j).State := fun j =>
    Fin.cases (motive := fun j => (LA j).State) sA (fun _ => PUnit.unit) j
  have hinl : ∀ (j : Fin (m + 1)) (q : Fin n × SubIn j) (a : (LA j).State)
      (s : (corruptRouter C (φ j κ C)).State),
      ((execMachine (φ j) (Sfam j) κ C).handle (.inl q)).run (a, s) =
        (fun y => ((y.1, ((a, y.2) : (execMachine (φ j) (Sfam j) κ C).State)) :
          Option (SubOut j) × (execMachine (φ j) (Sfam j) κ C).State)) <$>
          ((corruptRouter C (φ j κ C)).handle (.inl q)).run s := fun j q a s => by
    simp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp, StateT.run,
      StateT.lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
    rfl
  have hrep_pt : ∀ s j, repSub s j = ((fst j, s j) : (execMachine (φ j) (Sfam j) κ C).State) :=
    fun s j => by cases j using Fin.cases <;> rfl
  rw [map_eq_bind_pure_comp]
  refine (Machine.runFrom_interpret_intertwine (hetSessionRouter C fun j => φ j κ C)
    (Cslib.Crypto.Protocols.SSP.parFinDep fun j => execMachine (φ j) (Sfam j) κ C)
    (fun c : HetSubSessionCall (m + 1) n SubIn => ProbOracleComp.query (spec := hetSessionSpec n
      SubIn SubOut (HNQ m n SubIn NQ₂₀ TailNQ) (HNR m n SubOut NR₂₀ TailNR))
      ⟨c.session, .inl (c.party, c.input)⟩)
    (fun c : HetSubSessionCall (m + 1) n SubIn => ProbOracleComp.query (spec := hetSessionSpec n
      SubIn SubOut (HNQ m n SubIn NQ₁₀ TailNQ) (HNR m n SubOut NR₁₀ TailNR))
      ⟨c.session, .inl (c.party, c.input)⟩)
    (fun _ => True) (fun s₂ s₁ => s₁ = repSub s₂) prog
    (.of_forall (fun q => by cases q <;> trivial) _) sφ (repSub sφ) rfl
    (fun (a, t) => pure (a, repSub t)) pure (fun a _ _ h => by rw [h])
    fun c s₂ s₁ k₁ k₂ _ hR hk => ?_).trans (bind_pure _)
  subst hR
  dsimp only [hetSessionRouter] at repSub s₂ k₁ k₂ hk ⊢
  rw [Machine.runFrom_query, Machine.runFrom_query, Cslib.Crypto.Protocols.SSP.parFinDep_handle,
    Cslib.Crypto.Protocols.SSP.parFinDep_handle]
  dsimp only [Cslib.Crypto.Protocols.SSP.parFinDep] at repSub s₂ k₁ k₂ hk ⊢
  rw [hrep_pt s₂ c.session, hinl c.session (c.party, c.input) (fst c.session) (s₂ c.session)]
  dsimp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp, LA] at repSub fst s₂
  dsimp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp, LA] at k₁ k₂ hk hrep_pt ⊢
  simp only [Functor.map_map, bind_map_left]
  refine bind_congr fun y => hk y.1 (Function.update s₂ c.session y.2) _ (funext fun i => ?_)
  by_cases hi : i = c.session
  · rw [hi, Function.update_self, hrep_pt, Function.update_self]
  · rw [Function.update_of_ne hi, hrep_pt, hrep_pt, Function.update_of_ne hi]

private theorem mwrap_handle_sub {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₀ NR₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (C : Finset (Fin n)) (κ : ℕ) (j : Fin (m + 1)) (sq : HNQ m n SubIn NQ₀ TailNQ j)
    (sρ : (ρ κ C).State) :
    ((routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₀ TailNQ)
        (NR := HNR m n SubOut NR₀ TailNR)
        (hetReplyPkg (m + 1) SubOut (SSFinNR NR₀ TailNR)).inj (ρ κ C))).handle
        (.inr (.inr (.sub j sq)))).run sρ =
      (fun r => (Sum.inr (Sum.inr ⟨j, r⟩), sρ)) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut
          (HNQ m n SubIn NQ₀ TailNQ) (HNR m n SubOut NR₀ TailNR)) ⟨j, .inr sq⟩ := by
  dsimp only [routeCorrupt, routeNet]
  refine (StateT.run_map Sum.inr _ sρ).trans ?_
  refine (congrArg (_ <$> ·) (pkgMultiHybridWrap_handle_sub ρ κ C j sq sρ)).trans ?_
  exact (Functor.map_map _ _ _).trans rfl

private theorem liftNet_singleSlotLiftSub0 {α : Type} {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ n (SubIn 0) NQ₂₀)
      (RoutedNetR (SubOut 0) NR₂₀)) α) :
    liftNet (In := In) (Out := Out) (singleSlotLiftSub0 (In := In) (Out := Out) (NetQ := NetQ)
      (NetR := NetR) (SubIn := SubIn) (SubOut := SubOut) (NR₂₀ := NR₂₀) (TailNQ := TailNQ)
      (TailNR := TailNR) prog) =
      OracleComp.interpret (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec (protocolSpec n In Out
          (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₂₀ TailNQ)))
          (RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) ×
            HNR m n SubOut NR₂₀ TailNR i))))) (.inl k))
        fun q : RoutedNetQ n (SubIn 0) NQ₂₀ => singleSlotSub0ReplyBack <$>
          ProbOracleComp.query (spec := protocolSpec n In Out (RoutedNetQ n In
            (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₂₀ TailNQ))) (RoutedNetR Out (NetR ⊕
              ((i : Fin (m + 1)) × HNR m n SubOut NR₂₀ TailNR i)))) (.inr (.inr (.sub 0
                (q : HNQ m n SubIn NQ₂₀ TailNQ 0))))) prog := by
  dsimp only [liftNet, Machine.liftRightProgram, singleSlotLiftSub0]
  refine (OracleComp.interpret_interpret _ _ prog).trans (congrArg (OracleComp.interpret · prog)
    (funext fun x => ?_))
  cases x with
  | inl _ => rfl
  | inr _ =>
    simp only [OracleComp.sumHandler, OracleComp.interpret_map]
    rfl

private theorem runFrom_sub0_rep {α : Type} {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (C : Finset (Fin n)) (κ : ℕ)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n (SubIn 0) NQ₂₀)
      (RoutedNetR (SubOut 0) NR₂₀)) α)
    (sρ : (ρ κ C).State) (sφ : (hetSessionRouter C fun j => φ j κ C).State) :
    let MWrap := routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₂₀ TailNQ)
      (NR := HNR m n SubOut NR₂₀ TailNR)
      (hetReplyPkg (m + 1) SubOut (SSFinNR NR₂₀ TailNR)).inj (ρ κ C))
    let R₂ := hetSessionRouter C fun j => φ j κ C
    (MWrap.comp R₂).runFrom (liftNet (In := In) (Out := Out)
        (singleSlotLiftSub0 (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          (SubIn := SubIn) (SubOut := SubOut) (NR₂₀ := NR₂₀) (TailNQ := TailNQ)
          (TailNR := TailNR) prog)) (sρ, sφ) =
      (fun y => (y.1, (sρ, Function.update sφ 0 y.2))) <$>
        (corruptRouter C (φ 0 κ C)).runFrom (liftNet prog) (sφ 0) := by
  intro MWrap R₂
  dsimp only [hetSessionRouter, Cslib.Crypto.Protocols.SSP.parFinDep] at sφ
  let toH : RoutedNetQ n (SubIn 0) NQ₂₀ → HNQ m n SubIn NQ₂₀ TailNQ 0 := fun x => x
  let fromH : HNR m n SubOut NR₂₀ TailNR 0 → RoutedNetR (SubOut 0) NR₂₀ := fun x => x
  let mkState : (corruptRouter C (φ 0 κ C)).State → (MWrap.comp R₂).State := fun t =>
    ((sρ : MWrap.State), Function.update sφ 0 t)
  rw [liftNet_singleSlotLiftSub0]
  dsimp only [liftNet, Machine.liftRightProgram]
  refine (bind_pure _).symm.trans ((Machine.runFrom_interpret_intertwine (MWrap.comp R₂)
    (corruptRouter C (φ 0 κ C)) _ _ (fun _ => True) (fun sL s0 => sL = mkState s0) prog
    (.of_forall (fun q => by cases q <;> trivial) _) (sρ, sφ) (sφ 0)
    (Prod.ext rfl (Function.update_eq_self 0 sφ).symm) pure (fun x => pure (x.1, mkState x.2))
    (fun a _ _ h => by rw [h]) fun q sL s0 k₁ k₂ _ hR hk => ?_).trans (bind_pure_comp _ _))
  subst hR
  have hsub : ((MWrap.comp R₂).handle (.inr (.inr (.sub 0 (toH q))))).run (mkState s0) =
      (fun y => (Sum.inr (Sum.inr ⟨(0 : Fin (m + 1)), y.1⟩), mkState y.2)) <$>
        ((corruptRouter C (φ 0 κ C)).handle (.inr (toH q))).run s0 := by
    dsimp only [Machine.comp, StateT.run, mkState]
    refine (congrArg (_ <$> ·) (congrArg (fun pr => R₂.runFrom pr (Function.update sφ 0 s0))
      (mwrap_handle_sub ρ C κ 0 (toH q) sρ))).trans ?_
    refine (congrArg (_ <$> ·) (Machine.runFrom_map R₂ _ _ (Function.update sφ 0 s0))).trans ?_
    refine (congrArg (_ <$> ·) (congrArg (_ <$> ·)
      (Machine.runFrom_query R₂ _ (Function.update sφ 0 s0)))).trans ?_
    dsimp only [R₂, hetSessionRouter, Cslib.Crypto.Protocols.SSP.parFinDep, StateT.run]
    simp only [Function.update_self, Function.update_idem, Functor.map_map, Equiv.prodAssoc]
    rfl
  have hq2 : (corruptRouter C (φ 0 κ C)).runFrom (ProbOracleComp.query (spec := protocolSpec n
      (SubIn 0) (SubOut 0) (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀))
      (.inr q)) s0 = (fun y => (fromH y.1, y.2)) <$>
        ((corruptRouter C (φ 0 κ C)).handle (.inr (toH q))).run s0 :=
    (Machine.runFrom_query (corruptRouter C (φ 0 κ C)) (.inr (toH q)) s0).trans (id_map _).symm
  refine (congrArg (· >>= k₁) ((Machine.runFrom_map (MWrap.comp R₂) _ _ (mkState s0)).trans
    ((congrArg (_ <$> ·) (Machine.runFrom_query (MWrap.comp R₂) (.inr (.inr (.sub 0 (toH q))))
      (mkState s0))).trans (congrArg (_ <$> ·) hsub)))).trans (Eq.trans ?_
        (congrArg (· >>= k₂) hq2).symm)
  simp only [Functor.map_map, bind_map_left]
  refine bind_congr fun (r, t) => ?_
  have hback : singleSlotSub0ReplyBack (Out := Out) (NetR := NetR) (SubOut := SubOut)
      (NR₂₀ := NR₂₀) (TailNR := TailNR) (Sum.inr (Sum.inr ⟨(0 : Fin (m + 1)), r⟩)) = fromH r := by
    simp only [singleSlotSub0ReplyBack, ↓reduceDIte, fromH]
    exact cast_eq _ r
  rw [Prod.map, hback]
  exact hk (fromH r) (mkState t) t rfl

private theorem runFrom_congr_machine {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M₁ M₂ : Machine I E) (hM : M₁ = M₂) {α : Type} (prog : ProbOracleComp E α)
    (s₁ : M₁.State) (s₂ : M₂.State) (hs : HEq s₁ s₂) :
    HEq (M₁.runFrom prog s₁) (M₂.runFrom prog s₂) := by
  subst hM
  cases hs
  rfl

private theorem corruptRouter_comp_runFrom {n : ℕ} {In Out NetQ₁ NetR₁ : Type}
    {ιI₂ : Type} {I₂ : ιI₂ → Type} {α : Type}
    (C : Finset (Fin n))
    (A : Machine I₂ (protocolSpec n In Out NetQ₁ NetR₁))
    (B : Machine OracleSpec.empty I₂)
    (prog : ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)) α)
    (s : A.State × B.State) :
    (corruptRouter C (A.comp B)).runFrom prog s =
      ((routeCorrupt C A).comp B).runFrom prog s :=
  eq_of_heq (runFrom_congr_machine _ _ (corruptRouter_comp C A B) prog s s HEq.rfl)

private theorem execMachine_handle_inr_closeEval {n : ℕ} {In Out NetQ NetR AdvQ AdvR β : Type}
    (P : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (q : AdvQ)
    (st : (execMachine P A κ C).State)
    (f : (execMachine P A κ C).State → β) {γ : Type}
    (p : ProbOracleComp OracleSpec.empty γ)
    (g : γ → (AdvR × (A κ C).State) × (corruptRouter C (P κ C)).State)
    (hrun : (corruptRouter C (P κ C)).runFrom (liftNet (((A κ C).handle q).run st.1)) st.2 =
      g <$> p) :
    PMF.map (Prod.map id f)
        (Machine.closeProgram (((execMachine P A κ C).handle (.inr q)).run st)).eval =
      PMF.map (fun y => ((g y).1.1, f (((g y).1.2, (g y).2) : (execMachine P A κ C).State)))
        (Machine.closeProgram p).eval := by
  rw [execMachine_handle_inr]
  dsimp only [liftAdversary, Machine.liftRight]
  rw [hrun, Functor.map_map, Machine.closeProgram_map, ProbComp.eval_map, PMF.map_comp]
  rfl

private abbrev singleSlotTailState {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (e : Fin m) : (φ e.succ κ C).State → SSExecSt φ S₀ C κ e.succ := fun s =>
  (PUnit.unit, s)

private theorem singleSlot_pi_init_tail {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ) :
    Cslib.OracleComp.pi (fun e : Fin m => (execMachine (φ e.succ)
        (singleSlotSimFamily (NQ₁₀ := NQ₁₀) (NR₁₀ := NR₁₀) (NQ₂₀ := NQ₂₀) (NR₂₀ := NR₂₀)
          (TailNQ := TailNQ) (TailNR := TailNR) S₀ e.succ) κ C).init) =
      (fun (f : ∀ e : Fin m, (φ e.succ κ C).State) e =>
        singleSlotTailState φ S₀ C κ e (f e)) <$>
        Cslib.OracleComp.pi (fun e : Fin m => (φ e.succ κ C).init) := by
  rw [← pi_map_eq]
  refine congrArg Cslib.OracleComp.pi (funext fun e => ?_)
  dsimp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp,
    singleSlotSimFamily, dummyAdversary, Machine.id, corruptRouter, singleSlotTailState]
  simp only [Fin.cases_succ, ← bind_pure_comp]
  rfl

private theorem eval_init_singleSlot_eq {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ) :
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    let MWrap := routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
      (NR := HNR m n SubOut NR₁₀ TailNR)
      (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))
    let R₁ := Cslib.Crypto.Protocols.SSP.parFinDep fun j => execMachine (φ j) (Sfam j) κ C
    (execMachine (composeHetFamily ρ φ) (singleSlotSim In Out NetQ NetR S₀) κ C).init.eval.map
        (fun s => (s.2.1, singleSlotRepSub φ S₀ C κ s.1 s.2.2)) = (MWrap.comp R₁).init.eval := by
  intro Sfam MWrap R₁
  dsimp only [MWrap, R₁, Machine.comp, Cslib.Crypto.Protocols.SSP.parFinDep]
  rw [Cslib.OracleComp.pi_succ, singleSlot_pi_init_tail φ S₀ C κ]
  dsimp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp, composeHetFamily,
    pkgComposeHetFamily, corruptRouter_comp, hetSessionRouter, Cslib.Crypto.Protocols.SSP.parFinDep,
    corruptRouter, routeCorrupt, pkgMultiHybridWrap, singleSlotSim, singleSlotTailState]
  rw [Cslib.OracleComp.pi_succ]
  dsimp only [singleSlotSimFamily, Fin.cases_zero]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  pmf_swap

private theorem comp_MWrap_liftHetMultiParty_closeEval {α : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (q : Fin n × In ⊕ RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₁₀ TailNQ)))
    (outFn : α → protocolSpec n In Out
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₁₀ TailNQ)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i))) q)
    (prog : ProbOracleComp (hetMultiPartySpec (m + 1) n SubIn SubOut) (α × (ρ κ C).State))
    (sρ : (ρ κ C).State) (sA₀ : (S₀ κ C).State)
    (sφ : (hetSessionRouter C fun j => φ j κ C).State)
    (hMWrap : ((routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
        (NR := HNR m n SubOut NR₁₀ TailNR)
        (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))).handle q).run sρ =
      (fun p => (outFn p.1, p.2)) <$> liftHetMultiParty prog) :
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    let MWrap := routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
      (NR := HNR m n SubOut NR₁₀ TailNR)
      (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))
    let R₂ := hetSessionRouter C fun j => φ j κ C
    let R₁ := Cslib.Crypto.Protocols.SSP.parFinDep fun j => execMachine (φ j) (Sfam j) κ C
    (Machine.closeProgram (((MWrap.comp R₁).handle q).run
        ((sρ : MWrap.State), singleSlotRepSub φ S₀ C κ sA₀ sφ))).eval =
      PMF.map (fun p : (α × (ρ κ C).State) × R₂.State =>
          (outFn p.1.1, ((p.1.2 : MWrap.State), singleSlotRepSub φ S₀ C κ sA₀ p.2)))
        (Machine.closeProgram (R₂.runFrom (liftHetMultiParty prog) sφ)).eval := by
  intro Sfam MWrap R₂ R₁
  have hcompR : ((MWrap.comp R₁).handle q).run
      ((sρ : MWrap.State), singleSlotRepSub φ S₀ C κ sA₀ sφ) =
      (fun p : (_ × MWrap.State) × R₁.State => (p.1.1, (p.1.2, p.2))) <$>
        R₁.runFrom ((MWrap.handle q).run (sρ : MWrap.State))
          (singleSlotRepSub φ S₀ C κ sA₀ sφ) :=
    rfl
  have hprog : ((MWrap.comp R₁).handle q).run
      ((sρ : MWrap.State), singleSlotRepSub φ S₀ C κ sA₀ sφ) =
      (fun p : (α × (ρ κ C).State) × R₂.State =>
          (outFn p.1.1, ((p.1.2 : MWrap.State), singleSlotRepSub φ S₀ C κ sA₀ p.2))) <$>
        R₂.runFrom (liftHetMultiParty prog) sφ := by
    rw [hcompR, hMWrap]
    refine (congrArg (_ <$> ·) (Machine.runFrom_map R₁ _ _ _)).trans ?_
    refine (congrArg (_ <$> ·) (congrArg (_ <$> ·)
      (runFrom_liftHetMultiParty_rep φ S₀ C κ prog sA₀ sφ).symm)).trans ?_
    exact (Functor.map_map _ _ _).trans ((Functor.map_map _ _ _).trans rfl)
  exact (congrArg (fun pr => (Machine.closeProgram pr).eval) hprog).trans
    ((congrArg ProbComp.eval (Machine.closeProgram_map _ _)).trans (ProbComp.eval_map _ _))

private theorem eval_inl_singleSlot_eq {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (i : Fin n) (x : In)
    (st : (execMachine (composeHetFamily ρ φ) (singleSlotSim In Out NetQ NetR S₀) κ C).State) :
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    let MWrap := routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
      (NR := HNR m n SubOut NR₁₀ TailNR)
      (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))
    let R₁ := Cslib.Crypto.Protocols.SSP.parFinDep fun j => execMachine (φ j) (Sfam j) κ C
    let rep : (execMachine (composeHetFamily ρ φ)
        (singleSlotSim In Out NetQ NetR S₀) κ C).State → (MWrap.comp R₁).State := fun s =>
      (s.2.1, singleSlotRepSub φ S₀ C κ s.1 s.2.2)
    PMF.map (Prod.map id rep) (Machine.closeProgram (((execMachine (composeHetFamily ρ φ)
        (singleSlotSim In Out NetQ NetR S₀) κ C).handle (.inl (i, x))).run st)).eval =
      (Machine.closeProgram (((MWrap.comp R₁).handle (.inl (i, x))).run (rep st))).eval := by
  intro Sfam MWrap R₁ rep
  by_cases hi : i ∈ C
  · simp only [execMachine_handle_inl_of_mem _ _ κ C hi, MWrap, Machine.comp, routeCorrupt,
      corruptRouter, rep, hi, ↓reduceIte, StateT.run_pure, Machine.runFrom_pure, map_pure]
    dsimp only [StateT.run, Equiv.prodAssoc, Equiv.coe_fn_mk]
    simp only [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq]
  · rw [execMachine_handle_inl_of_notMem _ _ κ C hi]
    refine Eq.trans ?_ (comp_MWrap_liftHetMultiParty_closeEval (α := Option Out) ρ φ S₀ C κ
      (.inl (i, x)) id ((ρ κ C).handle (.inl (i, x)) st.2.1) st.2.1 st.1 st.2.2 (by
        simp only [routeCorrupt, pkgMultiHybridWrap, StateT.run, hi, ↓reduceIte, id_eq]
        exact (id_map _).symm)).symm
    simp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, StateT.run,
      pkgMultiHybridWrap, Machine.closeProgram_map, ProbComp.eval_map, PMF.map_comp]
    rfl

private theorem eval_singleSlot_route_rho_eq {α : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (q₁ : RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₁₀ TailNQ)))
    (q₂ : RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₂₀ TailNQ)))
    (prog : ProbOracleComp (hetMultiPartySpec (m + 1) n SubIn SubOut) (α × (ρ κ C).State))
    (out₂ : α → RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₂₀ TailNR i)))
    (out₁ : α → RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i)))
    (st : (execMachine (composeHetFamily ρ φ) (singleSlotSim In Out NetQ NetR S₀) κ C).State)
    (hSim : ((singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR)
        S₀ κ C).handle q₁).run st.1 =
      (fun r => (outerReply (Out := Out) (NetR := NetR)
        (OuterR₁ := (i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i)
        (OuterR₂ := (i : Fin (m + 1)) × HNR m n SubOut NR₂₀ TailNR i) r, st.1)) <$>
        ProbOracleComp.query (spec := netSpec _ (RoutedNetR Out
          (NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₂₀ TailNR i)))) q₂)
    (hCorrupt : ((corruptRouter C (composeHetFamily ρ φ κ C)).handle (.inr q₂)).run st.2 =
      (fun y : (α × (ρ κ C).State) × (hetSessionRouter C fun j => φ j κ C).State =>
        (out₂ y.1.1, (y.1.2, y.2))) <$>
        (hetSessionRouter C fun j => φ j κ C).runFrom (liftHetMultiParty prog) st.2.2)
    (hMWrap : ((routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
        (NR := HNR m n SubOut NR₁₀ TailNR)
        (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))).handle
        (.inr q₁)).run st.2.1 =
      (fun p => (out₁ p.1, p.2)) <$> liftHetMultiParty prog)
    (hOut : ∀ a, outerReply (Out := Out) (NetR := NetR)
      (OuterR₁ := (i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i)
      (OuterR₂ := (i : Fin (m + 1)) × HNR m n SubOut NR₂₀ TailNR i) (out₂ a) = out₁ a) :
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    let MWrap := routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
      (NR := HNR m n SubOut NR₁₀ TailNR)
      (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))
    let R₁ := Cslib.Crypto.Protocols.SSP.parFinDep fun j => execMachine (φ j) (Sfam j) κ C
    let rep : (execMachine (composeHetFamily ρ φ)
        (singleSlotSim In Out NetQ NetR S₀) κ C).State → (MWrap.comp R₁).State := fun s =>
      (s.2.1, singleSlotRepSub φ S₀ C κ s.1 s.2.2)
    PMF.map (Prod.map id rep) (Machine.closeProgram (((execMachine (composeHetFamily ρ φ)
        (singleSlotSim In Out NetQ NetR S₀) κ C).handle (.inr q₁)).run st)).eval =
      (Machine.closeProgram (((MWrap.comp R₁).handle (.inr q₁)).run (rep st))).eval := by
  intro Sfam MWrap R₁ rep
  have hlhs_run : (corruptRouter C (composeHetFamily ρ φ κ C)).runFrom (liftNet
      (((singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR)
        S₀ κ C).handle q₁).run st.1)) st.2 =
      (fun y : (α × (ρ κ C).State) × (hetSessionRouter C fun j => φ j κ C).State =>
        ((out₁ y.1.1, st.1), ((y.1.2, y.2) :
          (corruptRouter C (composeHetFamily ρ φ κ C)).State))) <$>
        (hetSessionRouter C fun j => φ j κ C).runFrom (liftHetMultiParty prog) st.2.2 := by
    refine (congrArg (fun pr => (corruptRouter C (composeHetFamily ρ φ κ C)).runFrom
      (liftNet pr) st.2) hSim).trans ?_
    refine (runFrom_liftNet_map_query _ _ q₂ st.2).trans ?_
    refine (congrArg (_ <$> ·) hCorrupt).trans ?_
    refine (Functor.map_map _ _ _).trans (congrArg (· <$> _)
      (funext fun y => Prod.ext (Prod.ext (hOut y.1.1) rfl) rfl))
  refine (execMachine_handle_inr_closeEval (composeHetFamily ρ φ)
    (singleSlotSim In Out NetQ NetR S₀) κ C q₁ st rep _ _ hlhs_run).trans ?_
  exact (comp_MWrap_liftHetMultiParty_closeEval ρ φ S₀ C κ (.inr q₁) out₁ prog
    st.2.1 st.1 st.2.2 hMWrap).symm

private theorem corrupt_composeHetFamily_inr_inl_mem {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (C : Finset (Fin n)) (κ : ℕ) (i : Fin n) (x : In) (hi : i ∈ C)
    (sP : (corruptRouter C (composeHetFamily ρ φ κ C)).State) :
    ((corruptRouter C (composeHetFamily ρ φ κ C)).handle (.inr (.inl (i, x)))).run sP =
      (fun y : (Option Out × (ρ κ C).State) × (hetSessionRouter C fun j => φ j κ C).State =>
        ((Sum.inl y.1.1 : RoutedNetR Out (NetR ⊕ ((k : Fin (m + 1)) ×
          HNR m n SubOut NR₂₀ TailNR k))), (y.1.2, y.2))) <$>
        (hetSessionRouter C fun j => φ j κ C).runFrom
          (liftHetMultiParty (((ρ κ C).handle (.inl (i, x))).run sP.1)) sP.2 := by
  rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
  dsimp only [corruptRouter] at sP ⊢
  rw [StateT.run_map]
  dsimp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, StateT.run, pkgMultiHybridWrap]
  simp only [Functor.map_map]
  rfl

private theorem corrupt_composeHetFamily_outer {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (C : Finset (Fin n)) (κ : ℕ) (nq : NetQ)
    (sP : (corruptRouter C (composeHetFamily ρ φ κ C)).State) :
    ((corruptRouter C (composeHetFamily ρ φ κ C)).handle (.inr (.inr (.outer nq)))).run sP =
      (fun y : (NetR × (ρ κ C).State) × (hetSessionRouter C fun j => φ j κ C).State =>
        ((Sum.inr (Sum.inl y.1.1) : RoutedNetR Out (NetR ⊕ ((k : Fin (m + 1)) ×
          HNR m n SubOut NR₂₀ TailNR k))), (y.1.2, y.2))) <$>
        (hetSessionRouter C fun j => φ j κ C).runFrom
          (liftHetMultiParty (((ρ κ C).handle (.inr nq)).run sP.1)) sP.2 := by
  rw [corruptRouter_handle_inr_inr]
  dsimp only [corruptRouter] at sP ⊢
  refine (StateT.run_map Sum.inr _ sP).trans ?_
  dsimp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, StateT.run, Equiv.prodAssoc,
    Equiv.coe_fn_mk, pkgMultiHybridWrap]
  refine (congrArg (_ <$> ·) (congrArg (_ <$> ·) (congrArg (fun pr =>
    (hetSessionRouter C fun j => φ j κ C).runFrom (liftHetMultiParty pr) sP.2)
    (StateT.run_map Sum.inl ((ρ κ C).handle (.inr nq)) sP.1)))).trans ?_
  rw [liftHetMultiParty_map, Machine.runFrom_map]
  exact (congrArg (_ <$> ·) (Functor.map_map _ _ _)).trans ((Functor.map_map _ _ _).trans rfl)

private theorem mwrap_outer_run {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (C : Finset (Fin n)) (κ : ℕ) (nq : NetQ) (sρ : (ρ κ C).State) :
    ((routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
        (NR := HNR m n SubOut NR₁₀ TailNR)
        (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))).handle
        (.inr (.inr (.outer nq)))).run sρ =
      (fun p : NetR × (ρ κ C).State => (Sum.inr (Sum.inl p.1), p.2)) <$>
        liftHetMultiParty (((ρ κ C).handle (.inr nq)).run sρ) := by
  dsimp only [routeCorrupt, routeNet]
  refine (StateT.run_map Sum.inr _ sρ).trans ?_
  dsimp only [pkgMultiHybridWrap, StateT.run]
  refine (congrArg (_ <$> ·) (congrArg liftHetMultiParty
    (StateT.run_map Sum.inl ((ρ κ C).handle (.inr nq)) sρ))).trans ?_
  rw [liftHetMultiParty_map]
  simp only [Functor.map_map]
  rfl

private theorem eval_inr_inl_notMem_singleSlot_eq {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (i : Fin n) (x : In) (hi : i ∉ C)
    (st : (execMachine (composeHetFamily ρ φ) (singleSlotSim In Out NetQ NetR S₀) κ C).State) :
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    let MWrap := routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
      (NR := HNR m n SubOut NR₁₀ TailNR)
      (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))
    let R₁ := Cslib.Crypto.Protocols.SSP.parFinDep fun j => execMachine (φ j) (Sfam j) κ C
    let rep : (execMachine (composeHetFamily ρ φ)
        (singleSlotSim In Out NetQ NetR S₀) κ C).State → (MWrap.comp R₁).State := fun s =>
      (s.2.1, singleSlotRepSub φ S₀ C κ s.1 s.2.2)
    PMF.map (Prod.map id rep) (Machine.closeProgram (((execMachine (composeHetFamily ρ φ)
        (singleSlotSim In Out NetQ NetR S₀) κ C).handle (.inr (.inl (i, x)))).run st)).eval =
      (Machine.closeProgram (((MWrap.comp R₁).handle (.inr (.inl (i, x)))).run (rep st))).eval := by
  intro Sfam MWrap R₁ rep
  have hlhs : ((execMachine (composeHetFamily ρ φ) (singleSlotSim In Out NetQ NetR S₀) κ
      C).handle (.inr (.inl (i, x)))).run st = pure (Sum.inl none, st) := by
    refine (execMachine_handle_inr _ _ κ C (.inl (i, x)) st).trans
      ((congrArg (_ <$> ·) (congrArg (fun pr => (corruptRouter C _).runFrom (liftNet pr) st.2)
        (singleSlotSim_handle_inl S₀ κ C (i, x) st.1))).trans ?_)
    refine (congrArg (_ <$> ·) (runFrom_liftNet_map_query _ _ (.inl (i, x)) st.2)).trans ?_
    simp only [corruptRouter_handle_inr_inl_of_notMem _ _ hi, StateT.run_pure, map_pure]
    rfl
  simp only [hlhs, MWrap, Machine.comp, routeCorrupt, routeNet, corruptRouter, rep, hi, ↓reduceIte,
    StateT.run_pure, Machine.runFrom_pure, map_pure]
  dsimp only [StateT.run, Equiv.prodAssoc, Equiv.coe_fn_mk]
  simp only [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq]

private theorem comp_MWrap_sub_closeEval {γ : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (j : Fin (m + 1)) (sq : HNQ m n SubIn NQ₁₀ TailNQ j)
    (pⱼ : ProbOracleComp OracleSpec.empty γ) (outF : γ → HNR m n SubOut NR₁₀ TailNR j)
    (stF : γ → (execMachine (φ j) (singleSlotSimFamily (TailNQ := TailNQ)
      (TailNR := TailNR) S₀ j) κ C).State)
    (sρ : (ρ κ C).State)
    (r₁ : (Cslib.Crypto.Protocols.SSP.parFinDep fun k =>
      execMachine (φ k) (singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀ k)
        κ C).State)
    (hj : ((execMachine (φ j) (singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR)
        S₀ j) κ C).handle (.inr sq)).run (r₁ j) = (fun y => (outF y, stF y)) <$> pⱼ) :
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    let MWrap := routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
      (NR := HNR m n SubOut NR₁₀ TailNR)
      (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))
    let R₁ := Cslib.Crypto.Protocols.SSP.parFinDep fun k => execMachine (φ k) (Sfam k) κ C
    (Machine.closeProgram (((MWrap.comp R₁).handle (.inr (.inr (.sub j sq)))).run
        ((sρ : MWrap.State), r₁))).eval =
      PMF.map (fun y => ((Sum.inr (Sum.inr ⟨j, outF y⟩) : RoutedNetR Out
          (NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i))),
          ((sρ : MWrap.State), Function.update r₁ j (stF y))))
        (Machine.closeProgram pⱼ).eval := by
  intro Sfam MWrap R₁
  have hcomp : ((MWrap.comp R₁).handle (.inr (.inr (.sub j sq)))).run ((sρ : MWrap.State), r₁) =
      (fun p : (_ × MWrap.State) × R₁.State => (p.1.1, (p.1.2, p.2))) <$>
        R₁.runFrom ((MWrap.handle (.inr (.inr (.sub j sq)))).run (sρ : MWrap.State)) r₁ := rfl
  have hR₁ : (R₁.handle ⟨j, .inr sq⟩).run r₁ =
      (fun x => (x.1, Function.update r₁ j x.2)) <$>
        ((execMachine (φ j) (Sfam j) κ C).handle (.inr sq)).run (r₁ j) := rfl
  have hprog : ((MWrap.comp R₁).handle (.inr (.inr (.sub j sq)))).run ((sρ : MWrap.State), r₁) =
      (fun y => ((Sum.inr (Sum.inr ⟨j, outF y⟩) : RoutedNetR Out
          (NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i))),
          ((sρ : MWrap.State), Function.update r₁ j (stF y)))) <$> pⱼ := by
    rw [hcomp]
    refine (congrArg (_ <$> ·) (congrArg (fun pr => R₁.runFrom pr r₁)
      (mwrap_handle_sub ρ C κ j sq sρ))).trans ?_
    refine (congrArg (_ <$> ·) (Machine.runFrom_map R₁ _ _ r₁)).trans ?_
    rw [Machine.runFrom_query, hR₁, hj]
    exact (congrArg (_ <$> ·) ((congrArg (_ <$> ·) (Functor.map_map _ _ pⱼ)).trans
      (Functor.map_map _ _ pⱼ))).trans ((Functor.map_map _ _ pⱼ).trans rfl)
  exact (congrArg (fun pr => (Machine.closeProgram pr).eval) hprog).trans
    ((congrArg ProbComp.eval (Machine.closeProgram_map _ pⱼ)).trans (ProbComp.eval_map _ _))

private theorem lhs_sub0_run {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (sq : HNQ m n SubIn NQ₁₀ TailNQ 0)
    (sA : (S₀ κ C).State) (sρ : (ρ κ C).State)
    (sφ : (hetSessionRouter C fun j => φ j κ C).State) :
    (corruptRouter C (composeHetFamily ρ φ κ C)).runFrom
        (liftNet (((singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR)
          S₀ κ C).handle (.inr (.sub 0 sq))).run sA)) (sρ, sφ) =
      (fun y : (RoutedNetR (SubOut 0) NR₁₀ × (S₀ κ C).State) ×
          (corruptRouter C (φ 0 κ C)).State =>
        (((Sum.inr (Sum.inr (⟨(0 : Fin (m + 1)), y.1.1⟩ :
            (i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i)), y.1.2),
          ((sρ, Function.update sφ 0 y.2) :
            (corruptRouter C (composeHetFamily ρ φ κ C)).State)))) <$>
        (corruptRouter C (φ 0 κ C)).runFrom
          (liftNet (((S₀ κ C).handle (sq : RoutedNetQ n (SubIn 0) NQ₁₀)).run sA)) (sφ 0) := by
  let R₂ := hetSessionRouter C fun j => φ j κ C
  rw [singleSlotSim_handle_sub0 S₀ κ C sq sA]
  change (corruptRouter C ((pkgMultiHybridWrap (hetReplyPkg (m + 1) SubOut
    (SSFinNR NR₂₀ TailNR)).inj (ρ κ C)).comp R₂)).runFrom (liftNet (singleSlotLiftSub0 _))
      (sρ, sφ) = _
  rw [corruptRouter_comp_runFrom C _ R₂]
  refine (runFrom_sub0_rep ρ φ C κ _ sρ sφ).trans ?_
  refine (congrArg (fun pr => _ <$> (corruptRouter C (φ 0 κ C)).runFrom pr (sφ 0))
    (liftNet_map _ (((S₀ κ C).handle (sq : RoutedNetQ n (SubIn 0) NQ₁₀)).run sA))).trans ?_
  refine (congrArg (_ <$> ·) (Machine.runFrom_map (corruptRouter C (φ 0 κ C)) _ _ (sφ 0))).trans ?_
  exact (Functor.map_map _ _ _).trans rfl

private theorem composeHetFamily_handle_sub {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (C : Finset (Fin n)) (κ : ℕ) (j : Fin (m + 1)) (sq : HNQ m n SubIn NQ₂₀ TailNQ j)
    (sρ : (ρ κ C).State) (sφ : (hetSessionRouter C fun k => φ k κ C).State) :
    ((composeHetFamily ρ φ κ C).handle (.inr (.sub j sq))).run ((sρ, sφ) :
        (composeHetFamily ρ φ κ C).State) =
      (fun r : HNR m n SubOut NR₂₀ TailNR j × (corruptRouter C (φ j κ C)).State =>
        ((Sum.inr (⟨j, r.1⟩ : (k : Fin (m + 1)) × HNR m n SubOut NR₂₀ TailNR k) :
          NetR ⊕ ((k : Fin (m + 1)) × HNR m n SubOut NR₂₀ TailNR k)),
          (sρ, Function.update sφ j r.2))) <$>
        ((corruptRouter C (φ j κ C)).handle (.inr sq)).run (sφ j) := by
  let R₂ := hetSessionRouter C fun k => φ k κ C
  have hcomp0 : ((composeHetFamily ρ φ κ C).handle (.inr (.sub j sq))).run
      ((sρ, sφ) : (composeHetFamily ρ φ κ C).State) =
      Equiv.prodAssoc _ _ _ <$> R₂.runFrom ((pkgMultiHybridWrap
        (hetReplyPkg (m + 1) SubOut (SSFinNR NR₂₀ TailNR)).inj (ρ κ C)).handle
          (.inr (.sub j sq)) sρ) sφ := rfl
  have hR₂ : (R₂.handle ⟨j, .inr sq⟩).run sφ = (fun x => (x.1, Function.update sφ j x.2)) <$>
      ((corruptRouter C (φ j κ C)).handle (.inr sq)).run (sφ j) := rfl
  rw [hcomp0]
  refine (congrArg (_ <$> ·) (congrArg (fun pr => R₂.runFrom pr sφ)
    (pkgMultiHybridWrap_handle_sub ρ κ C j sq sρ))).trans ?_
  refine (congrArg (_ <$> ·) (Machine.runFrom_map R₂ _ _ sφ)).trans ?_
  rw [Machine.runFrom_query, hR₂]
  exact (Functor.map_map _ _ _).trans ((Functor.map_map _ _ _).trans rfl)

private theorem lhs_subSucc_run {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (e : Fin m) (sq : HNQ m n SubIn NQ₁₀ TailNQ e.succ)
    (sA : (S₀ κ C).State) (sP : (corruptRouter C (composeHetFamily ρ φ κ C)).State) :
    let sq₂ : HNQ m n SubIn NQ₂₀ TailNQ e.succ := sq
    (corruptRouter C (composeHetFamily ρ φ κ C)).runFrom (liftNet (((singleSlotSim In Out NetQ
        NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ κ C).handle (.inr (.sub e.succ sq))).run
        sA)) sP =
      (fun y : HNR m n SubOut NR₂₀ TailNR e.succ × (corruptRouter C (φ e.succ κ C)).State =>
        ((hetNon0Reply (NR₁₀ := NR₁₀) e (.inr (.inr ⟨e.succ, y.1⟩)), sA),
          ((sP.1, Function.update sP.2 e.succ y.2) :
            (corruptRouter C (composeHetFamily ρ φ κ C)).State))) <$>
        ((corruptRouter C (φ e.succ κ C)).handle (.inr sq₂)).run (sP.2 e.succ) := by
  intro sq₂
  rw [singleSlotSim_handle_succ _ κ C e sq sA, liftNet_map, Machine.runFrom_map]
  have hq : liftNet (n := n) (In := In) (Out := Out) (ProbOracleComp.query (spec := netSpec
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₂₀ TailNQ))) (RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₂₀ TailNR i)))) (.inr (.sub e.succ sq))) =
      ProbOracleComp.query (spec := protocolSpec n In Out (RoutedNetQ n In (HetMultiNetQ (m + 1)
        NetQ (HNQ m n SubIn NQ₂₀ TailNQ))) (RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) ×
          HNR m n SubOut NR₂₀ TailNR i)))) (.inr (.inr (.sub e.succ sq₂))) := liftNet_query _
  rw [hq, Machine.runFrom_query, corruptRouter_handle_inr_inr]
  dsimp only [corruptRouter] at sP ⊢
  rw [StateT.run_map]
  refine (congrArg (_ <$> ·) (congrArg (_ <$> ·)
    (composeHetFamily_handle_sub ρ φ C κ e.succ sq₂ sP.1 sP.2))).trans ?_
  exact (congrArg (_ <$> ·) (Functor.map_map _ _ _)).trans ((Functor.map_map _ _ _).trans rfl)

private theorem exec_subSucc_eq {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j) (SSFinNQ NQ₂₀ TailNQ j)
      (SSFinNR NR₂₀ TailNR j))
    (S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀) (C : Finset (Fin n)) (κ : ℕ)
    (e : Fin m) (sq : HNQ m n SubIn NQ₁₀ TailNQ e.succ)
    (sA : (S₀ κ C).State) (sφ : (j : Fin (m + 1)) → (corruptRouter C (φ j κ C)).State) :
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    let sq₂ : HNQ m n SubIn NQ₂₀ TailNQ e.succ := sq
    ((execMachine (φ e.succ) (Sfam e.succ) κ C).handle (.inr sq)).run
        (singleSlotRepSub φ S₀ C κ sA sφ e.succ) =
      (fun x : HNR m n SubOut NR₂₀ TailNR e.succ × (corruptRouter C (φ e.succ κ C)).State =>
        ((x.1 : HNR m n SubOut NR₁₀ TailNR e.succ), ((PUnit.unit, x.2) :
          (execMachine (φ e.succ) (Sfam e.succ) κ C).State))) <$>
        ((corruptRouter C (φ e.succ κ C)).handle (.inr sq₂)).run (sφ e.succ) := by
  intro Sfam sq₂
  have hdm : ((Sfam e.succ κ C).handle sq).run (singleSlotRepSub φ S₀ C κ sA sφ e.succ).1 =
      (fun r : HNR m n SubOut NR₂₀ TailNR e.succ =>
        (r, (singleSlotRepSub φ S₀ C κ sA sφ e.succ).1)) <$> ProbOracleComp.query sq₂ := by
    change ((dummyAdversary n _ _ κ C).handle (sq : RoutedNetQ n (SubIn e.succ)
      (TailNQ e))).run PUnit.unit = _
    dsimp only [dummyAdversary, Machine.id]
    exact (StateT.run_lift _ _).trans (bind_pure_comp _ _)
  refine (execMachine_handle_inr (φ e.succ) (Sfam e.succ) κ C sq
    (singleSlotRepSub φ S₀ C κ sA sφ e.succ)).trans ?_
  refine (congrArg (_ <$> ·) (congrArg (fun pr => (corruptRouter C (φ e.succ κ C)).runFrom
    (liftNet pr) (singleSlotRepSub φ S₀ C κ sA sφ e.succ).2) hdm)).trans ?_
  refine (congrArg (_ <$> ·) (runFrom_liftNet_map_query _ _ sq₂ _)).trans ?_
  exact (Functor.map_map _ _ _).trans rfl

/-- Running `composeHetFamily ρ φ` against `singleSlotSim` has the same distribution as running it
against `hetMultiHybridSim (singleSlotSimFamily S₀)`. -/
theorem eval_exec_composeHetFamily_singleSlotSim_eq
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (φ : (j : Fin (m + 1)) → Protocol n (SubIn j) (SubOut j)
      (Fin.cases (motive := fun _ => Type) NQ₂₀ TailNQ j)
      (Fin.cases (motive := fun _ => Type) NR₂₀ TailNR j))
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j)))
      (RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) ×
          RoutedNetR (SubOut i) (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR i)))))
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily ρ φ) (singleSlotSim In Out NetQ NetR S₀) C Z κ z).eval =
      (exec (composeHetFamily ρ φ)
        (hetMultiHybridSim (singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀))
        C Z κ z).eval := by
  let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
  rw [eval_exec_composeHetFamily_hetMultiHybridSim ρ φ Sfam C Z κ z, absorbHetMultiHybrid,
    pkgAbsorbHetMultiHybrid, ← Machine.run_comp]
  let MWrap := routeCorrupt C (pkgMultiHybridWrap (NQ := HNQ m n SubIn NQ₁₀ TailNQ)
    (NR := HNR m n SubOut NR₁₀ TailNR)
    (hetReplyPkg (m + 1) SubOut (SSFinNR NR₁₀ TailNR)).inj (ρ κ C))
  let R₁ := Cslib.Crypto.Protocols.SSP.parFinDep fun j => execMachine (φ j) (Sfam j) κ C
  let rep : (execMachine (composeHetFamily ρ φ) (singleSlotSim In Out NetQ NetR S₀) κ C).State →
      (MWrap.comp R₁).State := fun s => (s.2.1, singleSlotRepSub φ S₀ C κ s.1 s.2.2)
  refine Cslib.Crypto.Protocols.SSP.eval_run_eq_of_represent
      (execMachine (composeHetFamily ρ φ) (singleSlotSim In Out NetQ NetR S₀) κ C)
      (MWrap.comp R₁) rep (eval_init_singleSlot_eq ρ φ S₀ C κ) (fun q st => ?_) (Z κ z)
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨j, sq⟩))
  · exact eval_inl_singleSlot_eq ρ φ S₀ C κ i x st
  · by_cases hi : i ∈ C
    · exact eval_singleSlot_route_rho_eq ρ φ S₀ C κ (.inl (i, x)) (.inl (i, x))
        (((ρ κ C).handle (.inl (i, x))).run st.2.1) Sum.inl Sum.inl st
        (singleSlotSim_handle_inl S₀ κ C (i, x) st.1)
        (corrupt_composeHetFamily_inr_inl_mem ρ φ C κ i x hi st.2) (by
          dsimp only [routeCorrupt, routeNet]
          simp only [hi, ↓reduceIte]
          exact StateT.run_map Sum.inl _ st.2.1) (fun _ => rfl)
    · exact eval_inr_inl_notMem_singleSlot_eq ρ φ S₀ C κ i x hi st
  · exact eval_singleSlot_route_rho_eq ρ φ S₀ C κ (.inr (.outer nq)) (.inr (.outer nq))
      (((ρ κ C).handle (.inr nq)).run st.2.1) (fun r => Sum.inr (Sum.inl r))
      (fun r => Sum.inr (Sum.inl r)) st (singleSlotSim_handle_outer S₀ κ C nq st.1)
      (corrupt_composeHetFamily_outer ρ φ C κ nq st.2) (mwrap_outer_run ρ C κ nq st.2.1)
      (fun _ => rfl)
  · cases j using Fin.cases with
    | zero =>
      refine (execMachine_handle_inr_closeEval (composeHetFamily ρ φ)
        (singleSlotSim In Out NetQ NetR S₀) κ C (.inr (.sub 0 sq)) st rep _ _
        (lhs_sub0_run ρ φ S₀ C κ sq st.1 st.2.1 st.2.2)).trans (Eq.trans ?_
          (comp_MWrap_sub_closeEval ρ φ S₀ C κ 0 sq _
            (fun y : (RoutedNetR (SubOut 0) NR₁₀ × (S₀ κ C).State) ×
              (corruptRouter C (φ 0 κ C)).State => y.1.1)
            (fun y => (y.1.2, y.2)) st.2.1 (singleSlotRepSub φ S₀ C κ st.1 st.2.2) (by
              rw [execMachine_handle_inr]
              dsimp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp]
              rfl)).symm)
      exact congrArg (fun fn => PMF.map fn _) (funext fun y => Prod.ext rfl (Prod.ext rfl
        (singleSlotRepSub_update_zero φ S₀ C κ st.1 y.1.2 st.2.2 y.2)))
    | succ e =>
      refine (execMachine_handle_inr_closeEval (composeHetFamily ρ φ)
        (singleSlotSim In Out NetQ NetR S₀) κ C (.inr (.sub e.succ sq)) st rep _ _
        (lhs_subSucc_run ρ φ S₀ C κ e sq st.1 st.2)).trans (Eq.trans ?_
          (comp_MWrap_sub_closeEval ρ φ S₀ C κ e.succ sq _
            (fun x : HNR m n SubOut NR₂₀ TailNR e.succ × (corruptRouter C (φ e.succ κ C)).State =>
              x.1)
            (fun x => (PUnit.unit, x.2)) st.2.1 (singleSlotRepSub φ S₀ C κ st.1 st.2.2)
            (exec_subSucc_eq φ S₀ C κ e sq st.1 st.2.2)).symm)
      refine congrArg (fun fn => PMF.map fn _) (funext fun y => Prod.ext ?_ (Prod.ext rfl
        (singleSlotRepSub_update_succ φ S₀ C κ st.1 st.2.2 e y.2)))
      dsimp only [Function.comp_apply, hetNon0Reply, HNR, SSFinNR, Fin.cases_succ]
      simp only [↓reduceDIte]
      exact congrArg (fun z : RoutedNetR (SubOut e.succ) (TailNR e) => (Sum.inr (Sum.inr (⟨e.succ,
        z⟩ : (i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i)) : RoutedNetR Out (NetR ⊕
        ((i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i)))) (eq_of_heq (cast_heq _ y.1))

/-- Concrete single-slot lifting bound: replacing session `0` (`π₀ ⇝ φ₀`) via `singleSlotSim S₀`
is bounded directly by session `0`'s advantage against `hetSessionHopEnv ... 0`. -/
theorem advantage_composeHetFamily_singleSlot_le
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (π₀ : Protocol n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀)
    (φ₀ : Protocol n (SubIn 0) (SubOut 0) NQ₂₀ NR₂₀)
    (tail : (e : Fin m) → Protocol n (SubIn e.succ) (SubOut e.succ) (TailNQ e) (TailNR e))
    (S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)) (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j => RoutedNetQ n (SubIn j)
        (Fin.cases (motive := fun _ => Type) NQ₁₀ TailNQ j)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × RoutedNetR (SubOut i)
        (Fin.cases (motive := fun _ => Type) NR₁₀ TailNR i))))) (κ : ℕ) (z : List Bool) :
    let π := singleSlotProto π₀ tail
    let φ := singleSlotProto φ₀ tail
    let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
    advantage (composeHetFamily ρ π) (composeHetFamily ρ φ) (dummyAdversary n _ _)
        (singleSlotSim In Out NetQ NetR S₀) C Z κ z ≤
      advantage π₀ φ₀ (dummyAdversary n _ _) S₀ C (hetSessionHopEnv C ρ π φ Sfam Z 0) κ z := by
  intro π φ Sfam
  rw [show advantage (composeHetFamily ρ π) (composeHetFamily ρ φ) (dummyAdversary n _ _)
      (singleSlotSim In Out NetQ NetR S₀) C Z κ z = advantage (composeHetFamily ρ π)
      (composeHetFamily ρ φ) (dummyAdversary n _ _) (hetMultiHybridSim Sfam) C Z κ z by
    dsimp only [advantage]
    rw [eval_exec_composeHetFamily_singleSlotSim_eq]]
  refine (advantage_composeHetFamily_le_sum ρ π φ Sfam C Z κ z).trans_eq ?_
  rw [Fin.sum_univ_succ]
  simp only [show ∀ e : Fin m, advantage (π e.succ) (φ e.succ) (dummyAdversary n _ _) (Sfam e.succ)
      C (hetSessionHopEnv C ρ π φ Sfam Z e.succ) κ z = 0 from
    fun e => Game.advantage_self _, Finset.sum_const_zero, add_zero]
  rfl

/-- Asymptotic strict-PPT single-slot UC composition: when session `0` (`π₀`) is computationally
emulated by `(φ₀, S₀)` and the outer hybrid protocol `ρ` plus tail protocols `tail e` are strict
PPT and reply-bounded, `composeHetFamily ρ (singleSlotProto π₀ tail)` is computationally emulated
by `composeHetFamily ρ (singleSlotProto φ₀ tail)` with `singleSlotSim S₀`. -/
theorem negligible_advantage_composeHetFamily_singleSlot_of_isPPT (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut}
    {π₀ : Protocol n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀}
    {φ₀ : Protocol n (SubIn 0) (SubOut 0) NQ₂₀ NR₂₀}
    {tail : (e : Fin m) → Protocol n (SubIn e.succ) (SubOut e.succ) (TailNQ e) (TailNR e)}
    {S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ fun j =>
        RoutedNetQ n (SubIn j) (Fin.cases NQ₁₀ TailNQ j)))
      (RoutedNetR Out
        (NetR ⊕ ((i : Fin (m + 1)) × RoutedNetR (SubOut i) (Fin.cases NR₁₀ TailNR i))))}
    {z : ℕ → List Bool} {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    {back₁₀ : WordPort NQ₁₀ NR₁₀} {tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits
      (encFinite (Fin n)))
    (hsubParty : ∀ j, ComputableInPolyTime (fun w => ((subParty j).queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party (WordPort.hetMultiNet net fun j =>
      WordPort.sum (subParty j) (singleSlotPort back₁₀ tailBack j))))
    (hρ : ρ.IsPPT party net subParty) (hρR : Machine.IsReplyBounded ρ
      (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (htail : ∀ e : Fin m, (tail e).IsPPT (subParty e.succ) (tailBack e))
    (htailR : ∀ e : Fin m, Machine.IsReplyBounded (tail e) WordInterface.empty
      (WordInterface.protocol (subParty e.succ) (tailBack e)))
    (h0 : ∀ D : Environment n (SubIn 0) (SubOut 0) (RoutedNetQ n (SubIn 0) NQ₁₀)
        (RoutedNetR (SubOut 0) NR₁₀),
      D.IsPPT (subParty 0) (WordPort.sum (subParty 0) back₁₀) →
      Negligible (fun κ => advantage π₀ φ₀ (dummyAdversary n _ _) S₀ C D κ (z κ))) :
    Negligible (fun κ =>
      advantage (composeHetFamily ρ (singleSlotProto π₀ tail))
        (composeHetFamily ρ (singleSlotProto φ₀ tail)) (dummyAdversary n _ _)
        (singleSlotSim In Out NetQ NetR S₀) C Z κ (z κ)) := by
  let π := singleSlotProto π₀ tail
  let φ := singleSlotProto φ₀ tail
  let Sfam := singleSlotSimFamily (TailNQ := TailNQ) (TailNR := TailNR) S₀
  have hD : (hetSessionHopEnv C ρ π φ Sfam Z 0).IsPPT
      (subParty 0) (WordPort.sum (subParty 0) back₁₀) :=
    hZ.hetSessionHopEnv C 0 hparty (fun k _ => hsubParty k) hρ hρR
      (Fin.cases (motive := fun j => 0 < j → _) (fun h => absurd h (lt_irrefl 0))
        fun e _ => htail e)
      (Fin.cases (motive := fun j => 0 < j → _) (fun h => absurd h (lt_irrefl 0))
        fun e _ => htailR e)
      (fun _ h => absurd h (Fin.not_lt_zero _)) (fun _ h => absurd h (Fin.not_lt_zero _))
  exact negligible_of_le (h0 _ hD) fun κ =>
    advantage_composeHetFamily_singleSlot_le ρ π₀ φ₀ tail S₀ C Z κ (z κ)

end SingleSlotSim

/-! ### Part B: Uniform strict-PPT closure for `singleSlotSim` -/

section SingleSlotSimPPT

variable {m n : ℕ}

private theorem certifiedStep_cond {ιJ ιK ιE : Type} {J : ιJ → Type} {K : ιK → Type}
    {E : ιE → Type} {M : ℕ → Finset (Fin n) → Machine J E}
    {iJ : WordInterface J} {iK : WordInterface K} {iE : WordInterface E}
    {chOut : Type} [Finite chOut] (cert : PPTCertificate M iJ iE)
    (cond : List Bool → Bool) (hcond : ComputableInPolyTime cond encBits encBool)
    {g₁ g₂ : PPTParam n → List Bool → ℕ}
    {step₁ step₂ : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp iK.Channel (List Bool × List Bool)}
    (h₁ : CertifiedStep cert iK g₁ step₁) (h₂ : CertifiedStep cert iK g₂ step₂) :
    CertifiedStep cert iK (fun p w => max (g₁ p w) (g₂ p w))
      (fun p ch w s => if cond w = true then step₁ p ch w s else step₂ p ch w s) := by
  refine ⟨Cslib.Probability.IsOraclePPTOn.cond (by
    dsimp only [Cslib.Probability.encHandlerCall]
    realize_ppt) h₁.ppt h₂.ppt,
    fun p ch w s res hres => ?_⟩
  by_cases hc : cond w = true
  · simp only [hc, ↓reduceIte] at hres
    exact le_trans (h₁.preserve p ch w s res hres) (Nat.add_le_add_left (le_max_left _ _) _)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hres
    exact le_trans (h₂.preserve p ch w s res hres) (Nat.add_le_add_left (le_max_right _ _) _)

/-- Polynomial-time query word decoding helper for `WordPort.sum party (WordPort.hetMultiNet net
subNet)`: exposes the `sub` slot index and payload query decoder cleanly on tagged words. -/
theorem singleSlot_decodeQuery_sum_hetMultiNet {In Out NetQ NetR : Type}
    {SubQ SubR : Fin (m + 1) → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subNet : (j : Fin (m + 1)) → WordPort (SubQ j) (SubR j)) (w : List Bool) :
    (WordPort.sum party (WordPort.hetMultiNet net subNet)).queryDecoder.decode w =
      if w.headD false then
        if w.tail.headD false then
          let j := (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail)
          .inr (.sub j ((subNet j).queryDecoder.decode (dropDelimited w.tail.tail)))
        else .inr (.outer (net.queryDecoder.decode w.tail.tail))
      else .inl (party.queryDecoder.decode w.tail) := by
  dsimp only [WordPort.sum, Decoder.sum, WordPort.hetMultiNet, WordPort.ofEquiv, Decoder.map,
    Decoder.mapEquiv]
  cases w.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases w.tail.headD false <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_pos, ↓reduceDIte] <;> rfl

/-- Polynomial-time reply word decoding helper for `WordPort.sum party (WordPort.hetMultiNet net
subNet)`: exposes the `sub` slot index and payload reply decoder cleanly on tagged words. -/
theorem singleSlot_decodeReply_sum_hetMultiNet {In Out NetQ NetR : Type}
    {SubQ SubR : Fin (m + 1) → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subNet : (j : Fin (m + 1)) → WordPort (SubQ j) (SubR j)) (w : List Bool) :
    (WordPort.sum party (WordPort.hetMultiNet net subNet)).replyDecoder.decode w =
      if w.headD false then
        if w.tail.headD false then
          let j := (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail)
          .inr (.inr ⟨j, (subNet j).replyDecoder.decode (dropDelimited w.tail.tail)⟩)
        else .inr (.inl (net.replyDecoder.decode w.tail.tail))
      else .inl (party.replyDecoder.decode w.tail) := by
  dsimp only [WordPort.sum, Decoder.sum, WordPort.hetMultiNet, WordPort.ofEquiv, Decoder.map,
    Decoder.mapEquiv]
  cases w.headD false <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases w.tail.headD false <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_pos, ↓reduceDIte] <;> rfl

/-- Map a slot-`0` reply encoding back to the unrouted slot-`0` reply word or `false :: c₀`. -/
@[expose] noncomputable def singleSlotSub0ReplyWord (m : ℕ) (c₀ w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false &&
      ((Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) == (0 : Fin (m + 1))) then
    dropDelimited w.tail.tail
  else false :: c₀

/-- `WordInterface.PortMap` embedding session `0`'s routed network interface into the composed
heterogeneous network interface of `WordPort.hetMultiNet`. -/
@[expose] noncomputable def singleSlotSub0PortMap {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₂₀ : WordPort NQ₂₀ NR₂₀) (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)) :
    WordInterface.PortMap (WordInterface.net (WordPort.sum (subParty 0) back₂₀))
      (WordInterface.net (WordPort.sum party (WordPort.hetMultiNet net fun j =>
        WordPort.sum (subParty j) (singleSlotPort back₂₀ tailBack j)))) where
  queryMap q₀ := .inr (.sub 0 q₀)
  replyBack _ := singleSlotSub0ReplyBack
  channelMap _ := ()
  wordMap _ w := true :: true :: encProd (encFinite (Fin (m + 1))) encBits ((0 : Fin (m + 1)), w)
  replyMap _ w := singleSlotSub0ReplyWord m ((subParty 0).reply none) w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap q w := by
    let subNet := fun j => WordPort.sum (subParty j) (singleSlotPort back₂₀ tailBack j)
    change (WordPort.sum (subParty 0) back₂₀).replyDecoder.decode _ =
      singleSlotSub0ReplyBack ((party.sum (net.hetMultiNet subNet)).replyDecoder.decode w)
    rw [singleSlot_decodeReply_sum_hetMultiNet party net subNet w]
    have hnone : (WordPort.sum (subParty 0) back₂₀).replyDecoder.decode
        (false :: (subParty 0).reply none) = .inl none :=
      (WordPort.sum (subParty 0) back₂₀).replyDecoder.decode_enc (.inl none)
    dsimp only [singleSlotSub0ReplyWord]
    cases w.headD false <;> cases w.tail.headD false <;> simp only [Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, singleSlotSub0ReplyBack, hnone]
    cases (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) using Fin.cases with
    | zero => rfl
    | succ e => simp only [beq_false_of_ne (Fin.succ_ne_zero e), Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, hnone, Fin.succ_ne_zero, ↓reduceDIte]
  wordMap_poly := by realize_ppt
  replyMap_poly := by
    unfold singleSlotSub0ReplyWord
    realize_ppt

/-- Prefix-slice reply bound for `singleSlotSub0PortMap.replyMap`. -/
theorem singleSlotSub0PortMap_reply_fit {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₂₀ : WordPort NQ₂₀ NR₂₀) (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
    (b : ℕ) (c : Unit) (w : List Bool) :
    ((singleSlotSub0PortMap party net subParty back₂₀ tailBack).replyMap c (List.take b w)).length ≤
      b + ((subParty 0).reply none).length + 1 := by
  dsimp only [singleSlotSub0PortMap, singleSlotSub0ReplyWord]
  split_ifs
  · have := List.length_take_le b w
    have := Cslib.Encoding.length_dropDelimited_le (List.take b w).tail.tail
    simp only [List.length_tail] at *
    omega
  · simp

/-- Word-level correctness of outer/party reply forwarding (`outerReply`). -/
theorem outerReplyWord_eq {In Out NetQ NetR : Type} {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂₀ : WordPort NQ₂₀ NR₂₀)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
    (r : RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) ×
      RoutedNetR (SubOut i) (Fin.cases NR₂₀ TailNR i)))) :
    let u := (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₂₀ tailBack j))).reply r
    (if u.headD false then if u.tail.headD false then false :: party.reply none else u else u) =
      (party.sum (net.hetMultiNet fun j => (subParty j).sum
        (singleSlotPort back₁₀ tailBack j))).reply (outerReply r) := by
  rcases r with ro | (rn | ⟨j, rj⟩) <;> rfl

/-- Word-level correctness of tail (`e.succ`) reply forwarding (`hetNon0Reply`). -/
theorem non0ReplyWord_eq {In Out NetQ NetR : Type} {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂₀ : WordPort NQ₂₀ NR₂₀)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)) (e : Fin m)
    (r : RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) ×
      RoutedNetR (SubOut i) (Fin.cases NR₂₀ TailNR i)))) :
    let u := (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₂₀ tailBack j))).reply r
    (if u.headD false && u.tail.headD false &&
        ((Decoder.finite (Fin (m + 1))).decode (undelimit u.tail.tail) == e.succ) then
      u else true :: true :: encProd (encFinite (Fin (m + 1))) encBits
        (e.succ, false :: (subParty e.succ).reply none)) =
      (party.sum (net.hetMultiNet fun j => (subParty j).sum
        (singleSlotPort back₁₀ tailBack j))).reply (hetNon0Reply (NR₁₀ := NR₁₀) e r) := by
  rcases r with _ | (_ | ⟨j, rj⟩)
  · rfl
  · rfl
  · let subNet := fun j => (subParty j).sum (singleSlotPort back₂₀ tailBack j)
    have hdec := (party.sum (net.hetMultiNet subNet)).replyDecoder.decode_enc (.inr (.inr ⟨j, rj⟩))
    rw [singleSlot_decodeReply_sum_hetMultiNet] at hdec
    have hj := congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj hdec))
    dsimp only [subNet] at hj
    dsimp only
    rw [hj]
    by_cases hje : j = e.succ
    · subst hje
      simp only [beq_self_eq_true, hetNon0Reply, ↓reduceDIte]
      rfl
    · simp only [beq_false_of_ne hje, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        hetNon0Reply, hje, ↓reduceDIte]
      rfl

private theorem certifiedStep_mapReply {ιJ ιK ιE : Type} {J : ιJ → Type} {K : ιK → Type}
    {E : ιE → Type} {M : ℕ → Finset (Fin n) → Machine J E} {iJ : WordInterface J}
    {iE : WordInterface E} (cert : PPTCertificate M iJ iE) (iK : WordInterface K)
    {chOut : Type} [Finite chOut] {g : PPTParam n → List Bool → ℕ} {step : PPTParam n → chOut →
      List Bool → List Bool → FunctionOracleComp iK.Channel (List Bool × List Bool)}
    (f : List Bool → List Bool → List Bool)
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => f p.1 p.2)
      (encProd encBits encBits) encBits)
    (h : CertifiedStep cert iK g step) :
    CertifiedStep cert iK g
      (fun p ch w s => (fun out => (f w out.1, out.2)) <$> step p ch w s) := by
  refine ⟨h.ppt.map_with (f := fun x out => (f x.2.1.2 out.1, out.2)) (by realize_ppt),
    fun p ch w s res hres => ?_⟩
  obtain ⟨⟨r, s'⟩, hmem, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  exact h.preserve p ch w s (r, s') hmem

private noncomputable def ssOtherReplyWord (m : ℕ) (c₀ : List Bool)
    (miss : Fin (m + 1) → List Bool) (w u : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false then
    let j := (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail)
    if u.headD false && u.tail.headD false &&
        ((Decoder.finite (Fin (m + 1))).decode (undelimit u.tail.tail) == j)
    then u else miss j
  else if u.headD false then if u.tail.headD false then false :: c₀ else u else u

section

variable {In Out NetQ NetR : Type} {SubIn SubOut : Fin (m + 1) → Type}
  {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
  (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂₀ : WordPort NQ₂₀ NR₂₀)
  (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))

private theorem adapt_singleSlotSub0PortMap {α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ n (SubIn 0) NQ₂₀)
      (RoutedNetR (SubOut 0) NR₂₀)) α) :
    (singleSlotSub0PortMap party net subParty back₂₀ tailBack).adapt prog =
      singleSlotLiftSub0 prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => rfl)

private theorem wordHandle_singleSlotSim_sub0
    {S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀}
    (codec : ∀ κ C, WordCodec (S₀ κ C).State) (p : PPTParam n) (w state : List Bool)
    (h1 : w.headD false = true) (h2 : w.tail.headD false = true)
    (hj0 : (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) = (0 : Fin (m + 1))) :
    let iK := WordInterface.net (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₂₀ tailBack j)))
    let iE := WordInterface.net (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₁₀ tailBack j)))
    let iSub₀ := WordInterface.net ((subParty 0).sum back₁₀)
    wordHandle (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀)
        iK iE codec p ((), w) state =
      (fun out => (true :: true :: encProd (encFinite (Fin (m + 1))) encBits
          ((0 : Fin (m + 1)), out.1), out.2)) <$>
        ((fun res : RoutedNetR (SubOut 0) NR₁₀ × (S₀ p.secParam p.corrupted).State =>
            (iSub₀.reply (iSub₀.decodeQuery () (dropDelimited w.tail.tail)) res.1,
              (codec p.secParam p.corrupted).enc res.2)) <$>
          ProbOracleComp.lowerWith iK p.replyBound ((singleSlotSub0PortMap party net subParty back₂₀
            tailBack).adapt (((S₀ p.secParam p.corrupted).handle (iSub₀.decodeQuery ()
              (dropDelimited w.tail.tail))).run
                ((codec p.secParam p.corrupted).decode state)))) := by
  intro iK iE iSub₀
  let subNet₁ : (j : Fin (m + 1)) →
      WordPort (HNQ m n SubIn NQ₁₀ TailNQ j) (HNR m n SubOut NR₁₀ TailNR j) :=
    fun j => (subParty j).sum (singleSlotPort back₁₀ tailBack j)
  let q₀ : HNQ m n SubIn NQ₁₀ TailNQ 0 :=
    ((subParty 0).sum back₁₀).queryDecoder.decode (dropDelimited w.tail.tail)
  have hq : iE.decodeQuery () w = .inr (.sub 0 q₀) := by
    change (party.sum (net.hetMultiNet subNet₁)).queryDecoder.decode w = _
    rw [singleSlot_decodeQuery_sum_hetMultiNet, h1, h2, hj0]
    rfl
  dsimp only [wordHandle]
  rw [hq, singleSlotSim_handle_sub0]
  dsimp only [singleSlotSim]
  rw [singleSlotLiftSub0_map,
    (adapt_singleSlotSub0PortMap party net subParty back₂₀ tailBack _).symm,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, Functor.map_map, Functor.map_map]
  rfl

private theorem wordHandle_singleSlotSim_fwd
    {S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀}
    (subNet₁ : (j : Fin (m + 1)) →
      WordPort (HNQ m n SubIn NQ₁₀ TailNQ j) (HNR m n SubOut NR₁₀ TailNR j))
    (subNet₂ : (j : Fin (m + 1)) →
      WordPort (HNQ m n SubIn NQ₂₀ TailNQ j) (HNR m n SubOut NR₂₀ TailNR j))
    (codec : ∀ κ C, WordCodec (S₀ κ C).State) (p : PPTParam n) (w state : List Bool)
    {qE : RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₁₀ TailNQ))}
    {qK : RoutedNetQ n In (HetMultiNetQ (m + 1) NetQ (HNQ m n SubIn NQ₂₀ TailNQ))}
    {g : RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₂₀ TailNR i)) →
      RoutedNetR Out (NetR ⊕ ((i : Fin (m + 1)) × HNR m n SubOut NR₁₀ TailNR i))}
    {f : List Bool → List Bool}
    (hqE : (WordInterface.net (party.sum (net.hetMultiNet subNet₁))).decodeQuery () w = qE)
    (hqK : (WordInterface.net (party.sum (net.hetMultiNet subNet₂))).decodeQuery () w = qK)
    (hsim : ((singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀ p.secParam
        p.corrupted).handle qE).run ((codec p.secParam p.corrupted).decode state) =
      (fun r => (g r, (codec p.secParam p.corrupted).decode state)) <$> ProbOracleComp.query qK)
    (hrep : ∀ r, (party.sum (net.hetMultiNet subNet₁)).reply (g r) =
      f ((party.sum (net.hetMultiNet subNet₂)).reply r)) :
    let iK := WordInterface.net (party.sum (net.hetMultiNet subNet₂))
    let iE := WordInterface.net (party.sum (net.hetMultiNet subNet₁))
    wordHandle (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀)
        iK iE codec p ((), w) state =
      (fun res => (f res.1, res.2)) <$> ((fun r => (iK.reply (iK.decodeQuery () w) r,
        (codec p.secParam p.corrupted).enc ((codec p.secParam p.corrupted).decode state))) <$>
          ProbOracleComp.lowerWith iK p.replyBound (ProbOracleComp.query
            (iK.decodeQuery () w))) := by
  intro iK iE
  have hstep : ProbOracleComp.lowerWith iK p.replyBound (((singleSlotSim In Out NetQ NetR
      (TailNQ := TailNQ) (TailNR := TailNR) S₀ p.secParam p.corrupted).handle qE).run
        ((codec p.secParam p.corrupted).decode state)) =
      (fun r => (g r, ((codec p.secParam p.corrupted).decode state : (singleSlotSim In Out NetQ
        NetR S₀ p.secParam p.corrupted).State))) <$> ProbOracleComp.lowerWith iK p.replyBound
          (ProbOracleComp.query qK) :=
    (congrArg (ProbOracleComp.lowerWith iK p.replyBound) hsim).trans
      (ProbOracleComp.simulate_map _ _ _)
  dsimp only [wordHandle]
  rw [hqE, (congrArg (_ <$> ·) hstep).trans (Functor.map_map _ _ _), hqK, Functor.map_map]
  exact congrArg (· <$> _) (funext fun r => Prod.ext (hrep r) rfl)

private theorem wordHandle_singleSlotSim_other
    {S₀ : SSAdversary n (SubIn 0) (SubOut 0) NQ₁₀ NR₁₀ NQ₂₀ NR₂₀}
    (codec : ∀ κ C, WordCodec (S₀ κ C).State) (p : PPTParam n) (w state : List Bool)
    (hnot0 : (w.headD false && w.tail.headD false && ((Decoder.finite (Fin (m + 1))).decode
      (undelimit w.tail.tail) == (0 : Fin (m + 1)))) = false) :
    let iK := WordInterface.net (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₂₀ tailBack j)))
    let iE := WordInterface.net (party.sum (net.hetMultiNet fun j =>
      (subParty j).sum (singleSlotPort back₁₀ tailBack j)))
    wordHandle (singleSlotSim In Out NetQ NetR (TailNQ := TailNQ) (TailNR := TailNR) S₀)
        iK iE codec p ((), w) state =
      (fun res => (ssOtherReplyWord m (party.reply none) (fun j => true :: true ::
          encProd (encFinite (Fin (m + 1))) encBits (j, false :: (subParty j).reply none)) w res.1,
          res.2)) <$>
        ((fun r => (iK.reply (iK.decodeQuery () w) r,
            (codec p.secParam p.corrupted).enc ((codec p.secParam p.corrupted).decode state))) <$>
          ProbOracleComp.lowerWith iK p.replyBound (ProbOracleComp.query
            (iK.decodeQuery () w))) := by
  intro iK iE
  let subNet₁ := fun j => (subParty j).sum (singleSlotPort back₁₀ tailBack j)
  let subNet₂ := fun j => (subParty j).sum (singleSlotPort back₂₀ tailBack j)
  have hdecE := singleSlot_decodeQuery_sum_hetMultiNet party net subNet₁ w
  have hdecK := singleSlot_decodeQuery_sum_hetMultiNet party net subNet₂ w
  by_cases h12 : (w.headD false && w.tail.headD false) = true
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
    cases hj : (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) using Fin.cases with
    | zero =>
      rw [h1, h2, hj] at hnot0
      cases hnot0
    | succ e =>
      rw [h1, h2, hj] at hdecE hdecK
      simp only [↓reduceIte] at hdecE hdecK
      exact wordHandle_singleSlotSim_fwd party net subNet₁ subNet₂ codec p w state hdecE hdecK
        (singleSlotSim_handle_succ S₀ p.secParam p.corrupted e _ _) fun r => by
          dsimp only [ssOtherReplyWord]
          rw [h1, h2, hj]
          simp only [Bool.true_and, ↓reduceIte]
          exact (non0ReplyWord_eq party net subParty back₁₀ back₂₀ tailBack e r).symm
  · have hout : ∀ {SubQ SubR : Fin (m + 1) → Type} (sn : (j : Fin (m + 1)) →
        WordPort (SubQ j) (SubR j)), (WordInterface.net (party.sum
          (net.hetMultiNet sn))).decodeQuery () w = if w.headD false then
          .inr (.outer (net.queryDecoder.decode w.tail.tail)) else
          .inl (party.queryDecoder.decode w.tail) := fun sn => by
      change (party.sum (net.hetMultiNet sn)).queryDecoder.decode w = _
      rw [singleSlot_decodeQuery_sum_hetMultiNet]
      cases h1 : w.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · have h2 : w.tail.headD false = false :=
          Bool.eq_false_of_ne_true fun h => h12 (Bool.and_eq_true _ _ |>.mpr ⟨h1, h⟩)
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
    exact wordHandle_singleSlotSim_fwd party net subNet₁ subNet₂ codec p w state (hout subNet₁)
      (hout subNet₂) (by cases w.headD false <;> rfl) fun r => by
        simp only [ssOtherReplyWord, h12, Bool.false_eq_true, ↓reduceIte]
        exact (outerReplyWord_eq party net subParty back₁₀ back₂₀ tailBack r).symm

end

/-- Lift a `PPTCertificate` for `S₀` through `singleSlotSim` over
`party.sum (net.hetMultiNet _)`. -/
noncomputable def PPTCertificate.singleSlotSim {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    {S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂₀ : WordPort NQ₂₀ NR₂₀)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
    (cert₀ : PPTCertificate S₀ (WordInterface.net ((subParty 0).sum back₂₀))
      (WordInterface.net ((subParty 0).sum back₁₀))) :
    PPTCertificate (singleSlotSim In Out NetQ NetR S₀) (WordInterface.net (party.sum
      (net.hetMultiNet fun j => (subParty j).sum (singleSlotPort back₂₀ tailBack j))))
      (WordInterface.net (party.sum (net.hetMultiNet fun j =>
        (subParty j).sum (singleSlotPort back₁₀ tailBack j)))) :=
  let iK := WordInterface.net (party.sum (net.hetMultiNet fun j =>
    (subParty j).sum (singleSlotPort back₂₀ tailBack j)))
  let iE := WordInterface.net (party.sum (net.hetMultiNet fun j =>
    (subParty j).sum (singleSlotPort back₁₀ tailBack j)))
  let c₀ := ((subParty 0).reply none).length + 1
  let isSub0 := fun w : List Bool => w.headD false && w.tail.headD false &&
    ((Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) == (0 : Fin (m + 1)))
  let g := fun (p : PPTParam n) (w : List Bool) =>
    cert₀.growth ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ (dropDelimited w.tail.tail)
  let hsub0 := certifiedStep_mapReply cert₀ iK (chOut := Unit) (fun _ u => true :: true ::
    encProd (encFinite (Fin (m + 1))) encBits ((0 : Fin (m + 1)), u)) (by realize_ppt)
    (CertifiedStep.adapt cert₀ (singleSlotSub0PortMap party net subParty back₂₀ tailBack)
      (fun p => ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩) (by fun_prop) (fun _ => rfl)
      (fun _ => rfl) (fun p _ w => singleSlotSub0PortMap_reply_fit party net subParty back₂₀
        tailBack p.replyBound () w) () (fun w => dropDelimited w.tail.tail) (by realize_ppt)
      fun _ _ => le_rfl)
  let miss : Fin (m + 1) → List Bool := fun j =>
    true :: true :: encProd (encFinite (Fin (m + 1))) encBits (j, false :: (subParty j).reply none)
  have hmiss : ComputableInPolyTime miss (encFinite (Fin (m + 1))) encBits :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Fin (m + 1))) (tag := _root_.id)
      (branch := fun j _ => miss j) (by realize_ppt) fun _ => .const _
  let hother := certifiedStep_mapReply cert₀ iK (chOut := Unit) (ssOtherReplyWord m
    (party.reply none) miss) (by
      unfold ssOtherReplyWord
      realize_ppt) (CertifiedStep.forward cert₀ iK (g := fun _ _ => 0) () id (by realize_ppt))
  let hstep : CertifiedStep cert₀ iK (fun p w => max (g p w) 0) (fun p ch w s =>
      wordHandle (UC.singleSlotSim In Out NetQ NetR S₀) iK iE cert₀.codec p (ch, w) s) := by
    refine (certifiedStep_cond cert₀ isSub0 (by
      dsimp [isSub0]
      realize_ppt) hsub0 hother).congr fun p _ w state => ?_
    by_cases hc : isSub0 w = true
    · obtain ⟨⟨hc1, hc2⟩, hc3⟩ := (by simpa only [isSub0, Bool.and_eq_true, beq_iff_eq] using hc :
        (w.headD false = true ∧ w.tail.headD false = true) ∧
          (Decoder.finite (Fin (m + 1))).decode (undelimit w.tail.tail) = (0 : Fin (m + 1)))
      simp only [hc, ↓reduceIte]
      exact wordHandle_singleSlotSim_sub0 party net subParty back₁₀ back₂₀ tailBack cert₀.codec p
        w state hc1 hc2 hc3
    · have hc' : isSub0 w = false := Bool.eq_false_of_ne_true hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      exact wordHandle_singleSlotSim_other party net subParty back₁₀ back₂₀ tailBack cert₀.codec p
        w state hc'
  let hshift : ComputableInPolyTime (fun x : PPTParam n × List Bool => ((⟨x.1.secParam,
      x.1.replyBound + c₀, x.1.corrupted⟩ : PPTParam n), dropDelimited x.2.tail.tail))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) :=
    ComputableInPolyTime.prod (by fun_prop) (by realize_ppt)
  ⟨cert₀.codec, cert₀.init, hstep.ppt, cert₀.normalize, g, cert₀.growth_poly.comp
    hshift.polyBounded_length, fun p req s res hres => by
      have hp := hstep.preserve p req.1 req.2 s res hres
      rwa [Nat.max_zero] at hp⟩

/-- Preserves `Adversary.IsPPT` under single-slot lifting `singleSlotSim`. -/
theorem Adversary.IsPPT.singleSlotSim {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {TailNQ TailNR : Fin m → Type}
    {S₀ : Adversary n (RoutedNetQ n (SubIn 0) NQ₁₀) (RoutedNetR (SubOut 0) NR₁₀)
      (RoutedNetQ n (SubIn 0) NQ₂₀) (RoutedNetR (SubOut 0) NR₂₀)}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₁₀ : WordPort NQ₁₀ NR₁₀) (back₂₀ : WordPort NQ₂₀ NR₂₀)
    (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e))
    (hS₀ : S₀.IsPPT ((subParty 0).sum back₂₀) ((subParty 0).sum back₁₀)) :
    (UC.singleSlotSim In Out NetQ NetR S₀).IsPPT
      (party.sum (net.hetMultiNet fun j => (subParty j).sum (singleSlotPort back₂₀ tailBack j)))
      (party.sum (net.hetMultiNet fun j => (subParty j).sum (singleSlotPort back₁₀ tailBack j))) :=
  let ⟨cert₀⟩ := hS₀
  ⟨cert₀.singleSlotSim party net subParty back₁₀ back₂₀ tailBack⟩

end SingleSlotSimPPT

/-! ### Part C: Steady-growth composition with `SSP.parFinDep` and `hetSessionRouter` -/

section SingleSlotCompPPT

open Cslib.Crypto.Protocols.SSP Cslib.Encoding

variable {m n : ℕ}

/-- Lowering a `WordInterface.empty` computation does not depend on `replyBound`. -/
theorem lowerWith_empty_eq_zero {α : Type} (b : ℕ) (prog : ProbOracleComp OracleSpec.empty α) :
    ProbOracleComp.lowerWith WordInterface.empty b prog =
      ProbOracleComp.lowerWith WordInterface.empty 0 prog :=
  congrArg (ProbOracleComp.simulate · prog) (funext fun q => q.elim)

private theorem polynomial_eval_le_const_mul_pow (P : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ x : ℕ, P.eval x ≤ C * (x + 1) ^ d := by
  refine ⟨∑ i ∈ P.support, P.coeff i, P.natDegree, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left
    (Nat.le_succ x) i).trans (Nat.pow_le_pow_right (Nat.succ_pos x)
    (Polynomial.le_natDegree_of_mem_supp _ hi)))

/-- For fixed `n`, `(⟨p.secParam, 0, p.corrupted⟩, w)` has encoded length polynomially bounded in
`p.secParam + w.length + 1`, independent of `p.replyBound`. -/
theorem length_encPPTParam_zeroReply :
    ∃ c d : ℕ, ∀ (p : PPTParam n) (w : List Bool),
      ((encProd (encPPTParam n) encBits) (⟨p.secParam, 0, p.corrupted⟩, w)).length ≤
        c * (p.secParam + w.length + 1) ^ d := by
  have hf : ComputableInPolyTime (fun x : (ℕ × List Bool) × Finset (Fin n) =>
      (⟨x.1.1, 0, x.2⟩, x.1.2)) (encProd (encProd encUnary encBits) (encFinite (Finset (Fin n))))
      (encProd (encPPTParam n) encBits) := ComputableInPolyTime.prod
    (encPPTParam_mk_polyTime n (by realize_ppt) (by realize_ppt) (by realize_ppt)) (by realize_ppt)
  obtain ⟨P, hP⟩ := hf.polyBounded_length.exists_polynomial
  obtain ⟨C, d, hC⟩ := polynomial_eval_le_const_mul_pow P
  let Mfin := Finset.univ.sup fun C : Finset (Fin n) => (encFinite (Finset (Fin n)) C).length
  refine ⟨C * (4 * (Mfin + 2)) ^ d, d, fun p w => ?_⟩
  have hm := Finset.le_sup (f := fun C : Finset (Fin n) => (encFinite (Finset (Fin n)) C).length)
    (Finset.mem_univ p.corrupted)
  have hlen : ((encProd (encProd encUnary encBits) (encFinite (Finset (Fin n))))
        ((p.secParam, w), p.corrupted)).length + 1 ≤
      4 * (Mfin + 2) * (p.secParam + w.length + 1) := by
    simp only [length_encProd, encUnary_apply, List.length_replicate,
      Turing.MultiTapeTM.encBits_apply]
    nlinarith [Nat.le_mul_of_pos_right Mfin (Nat.succ_pos (p.secParam + w.length))]
  have h2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlen d)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at h2
  exact ((hP ((p.secParam, w), p.corrupted)).trans (hC _)).trans h2

/-- Any `PPTCertificate M WordInterface.empty iE` enjoys uniform polynomial state growth in
`(p.secParam, |(iE.request q)|)` independent of `p.replyBound`. -/
theorem PPTCertificate.preserve_zeroReplyBound_poly {ιE : Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine Cslib.OracleSpec.empty E} {iE : WordInterface E}
    (cert : PPTCertificate M WordInterface.empty iE) :
    ∃ c d : ℕ, ∀ (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State)
      (y : E q × (M p.secParam p.corrupted).State), y ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty p.replyBound (((M p.secParam
          p.corrupted).handle q).run s)) → ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
        ((cert.codec p.secParam p.corrupted).enc s).length +
          c * (p.secParam + (iE.request q).length + 1) ^ d := by
  obtain ⟨P, hP⟩ := cert.growth_poly.exists_polynomial
  obtain ⟨CP, dP, hCP⟩ := polynomial_eval_le_const_mul_pow P
  obtain ⟨cL, dL, hL⟩ := length_encPPTParam_zeroReply (n := n)
  refine ⟨CP * (cL + 1) ^ dP, dL * dP, fun p q s y hy => ?_⟩
  rw [lowerWith_empty_eq_zero] at hy
  have hpre := cert.preserve ⟨p.secParam, 0, p.corrupted⟩ (iE.channel q, iE.request q) s _ (by
    dsimp only [wordHandle]
    rw [iE.decodeQuery_request, WordCodec.decode_enc]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩)
  have hlen : ((encProd (encPPTParam n) encBits)
        (⟨p.secParam, 0, p.corrupted⟩, iE.request q)).length + 1 ≤
      (cL + 1) * (p.secParam + (iE.request q).length + 1) ^ dL := by
    nlinarith [hL p (iE.request q),
      Nat.one_le_pow dL (p.secParam + (iE.request q).length + 1) (Nat.succ_pos _)]
  exact hpre.trans (Nat.add_le_add_left ((hP _).trans ((hCP _).trans ((Nat.mul_le_mul_left CP
    (Nat.pow_le_pow_left hlen dP)).trans_eq (by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]))))
    _)

private theorem computable_const_mul_pow_unary (c d : ℕ) :
    ComputableInPolyTime (fun x : ℕ => c * x ^ d) encUnary encUnary := by
  induction d with
  | zero =>
    simp only [pow_zero, mul_one]
    exact .const _
  | succ d ih =>
    rw [show (fun x : ℕ => c * x ^ (d + 1)) = fun x => (c * x ^ d) * x from funext fun _ => by ring]
    realize_ppt

private theorem length_apply_le_finPiCodec {k : ℕ} {S : Fin k → Type}
    (c : (j : Fin k) → WordCodec (S j)) (s : (j : Fin k) → S j) (j : Fin k) :
    ((c j).enc (s j)).length ≤ ((finPiCodec c).enc s).length :=
  length_le_encList_of_mem encBits (List.mem_ofFn.mpr ⟨j, rfl⟩)

private abbrev SSDepMach {m n : ℕ} {ι : Fin (m + 1) → Type} {E : (j : Fin (m + 1)) → ι j → Type}
    (M₀ : ℕ → Finset (Fin n) → Machine Cslib.OracleSpec.empty (E 0))
    (Mtail : (e : Fin m) → ℕ → Finset (Fin n) → Machine Cslib.OracleSpec.empty (E e.succ)) :
    (j : Fin (m + 1)) → ℕ → Finset (Fin n) → Machine Cslib.OracleSpec.empty (E j) :=
  Fin.cases (motive := _) M₀ Mtail

private theorem step_mul_pow_le {a b c d r : ℕ} (hr : 0 < r) (h : a ≤ b) :
    c * a ^ d ≤ c * b ^ d * r :=
  (Nat.mul_le_mul_left c ((Nat.pow_le_pow_left h d).trans
    (Nat.le_mul_of_pos_right _ hr))).trans_eq (Nat.mul_assoc _ _ _).symm

private theorem parFinDep_singleSlot_step {ι : Fin (m + 1) → Type}
    {E : (j : Fin (m + 1)) → ι j → Type} {M₀ : ℕ → Finset (Fin n) → Machine
      Cslib.OracleSpec.empty (E 0)} {Mtail : (e : Fin m) → ℕ → Finset (Fin n) → Machine
      Cslib.OracleSpec.empty (E e.succ)} {iSub : (j : Fin (m + 1)) → WordInterface (E j)}
    (d₀ : PPTCertificate M₀ WordInterface.empty (iSub 0)) {tail : (e : Fin m) → PPTCertificate
      (Mtail e) WordInterface.empty (iSub e.succ)} {c₀ deg₀ c_s deg_s c_t deg_t : ℕ}
    (hrep₀ : ∀ (p : PPTParam n) q s (y : E 0 q × _), y ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound (((M₀ p.secParam
        p.corrupted).handle q).run s)) → ((iSub 0).reply q y.1).length ≤ ((d₀.codec p.secParam
        p.corrupted).enc s).length + c₀ * (p.secParam + ((iSub 0).request q).length + 1) ^ deg₀)
    (hst₀ : ∀ (p : PPTParam n) q s (y : E 0 q × _), y ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound (((M₀ p.secParam
        p.corrupted).handle q).run s)) → ((d₀.codec p.secParam p.corrupted).enc y.2).length ≤
        ((d₀.codec p.secParam p.corrupted).enc s).length + c_s * (p.secParam +
          ((iSub 0).request q).length + 1) ^ deg_s)
    (htail : ∀ e : Fin m, StepPolyBounded (tail e) c_t deg_t)
    (budget : PPTParam n → List Bool → ℕ) :
    let d : (j : Fin (m + 1)) → PPTCertificate (SSDepMach M₀ Mtail j) WordInterface.empty
      (iSub j) := Fin.cases (motive := _) d₀ tail
    let K : PPTParam n → List Bool → ℕ := fun p w => c₀ * (p.secParam + budget p w) ^ deg₀ +
      2 * c_s * (p.secParam + budget p w) ^ deg_s + 2 * c_t * (budget p w) ^ deg_t
    ∀ (p : PPTParam n) (w : List Bool) (q : (j : Fin (m + 1)) × ι j) s y,
      ((depSessionInterface iSub).request q).length + 1 ≤ budget p w → y ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty p.replyBound (((parFinDep fun j =>
          SSDepMach M₀ Mtail j p.secParam p.corrupted).handle q).run s)) →
      ((depSessionInterface iSub).reply q y.1).length ≤ (((parFinDepCert d).codec p.secParam
        p.corrupted).enc s).length + K p w * (((depSessionInterface iSub).request q).length + 1)
        ∧ (((parFinDepCert d).codec p.secParam p.corrupted).enc y.2).length ≤
          (((parFinDepCert d).codec p.secParam p.corrupted).enc s).length +
            K p w * (((depSessionInterface iSub).request q).length + 1) := by
  intro d K p w ⟨j, q⟩ s y hreq hy
  dsimp only [parFinDep_handle] at hy
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hy
  obtain ⟨yj, hyj, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  rw [parFinDepCert_codec]
  let cs := fun k => (d k).codec p.secParam p.corrupted
  cases j using Fin.cases with
  | zero =>
    have hbase : p.secParam + ((iSub 0).request q).length + 1 ≤ p.secParam + budget p w :=
      (Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left hreq _)
    exact ⟨(hrep₀ p q (s 0) yj hyj).trans (Nat.add_le_add (length_apply_le_finPiCodec cs s 0)
        ((step_mul_pow_le (Nat.succ_pos _) hbase).trans (Nat.mul_le_mul_right _
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))),
      ((length_finPiCodec_update_le _ s 0 yj.2 (hst₀ p q (s 0) yj hyj)).trans (Nat.add_le_add_left
          (le_of_eq (Nat.mul_assoc 2 c_s _).symm) _)).trans (Nat.add_le_add_left
        ((step_mul_pow_le (c := 2 * c_s) (Nat.succ_pos _) hbase).trans (Nat.mul_le_mul_right _
          ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))) _)⟩
  | succ e =>
    obtain ⟨hR, hS⟩ := htail e p q (s e.succ) yj hyj
    exact ⟨hR.trans (Nat.add_le_add (length_apply_le_finPiCodec cs s e.succ)
        ((step_mul_pow_le (Nat.succ_pos _) hreq).trans (Nat.mul_le_mul_right _
          ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left c_t (by decide))).trans
            (Nat.le_add_left _ _))))),
      ((length_finPiCodec_update_le _ s e.succ yj.2 hS).trans (Nat.add_le_add_left
          (le_of_eq (Nat.mul_assoc 2 c_t _).symm) _)).trans (Nat.add_le_add_left
        ((step_mul_pow_le (c := 2 * c_t) (Nat.succ_pos _) hreq).trans
          (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) _)⟩

/-- Certifies `Machine.IsPPTFamily` for a steady-growth caller composed with `SSP.parFinDep` when
session `0` has any `PPTCertificate` and polynomial reply bound while tail sessions `Fin m` obey a
uniform `StepPolyBounded` bound. -/
theorem parFinDep_singleSlot_isPPT_comp {ι : Fin (m + 1) → Type}
    {E : (j : Fin (m + 1)) → ι j → Type} {ιE : Type} {OutE : ιE → Type}
    {A : ℕ → Finset (Fin n) → Machine (depSessionSpec E) OutE}
    {M₀ : ℕ → Finset (Fin n) → Machine Cslib.OracleSpec.empty (E 0)}
    {Mtail : (e : Fin m) → ℕ → Finset (Fin n) → Machine Cslib.OracleSpec.empty (E e.succ)}
    {iSub : (j : Fin (m + 1)) → WordInterface (E j)} {iE : WordInterface OutE}
    (a : PPTCertificate A (depSessionInterface iSub) iE)
    (steady : ∀ p b w, a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w)
    (budget : PPTParam n → List Bool → ℕ) (hbudget : ComputableInPolyTime (fun x : PPTParam n ×
      List Bool => budget x.1 x.2) (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ p (req : iE.Channel × List Bool) s, OracleComp.IsCostBounded
      (depSessionInterface iSub).requestCost (((A p.secParam p.corrupted).handle
        (iE.decodeQuery req.1 req.2)).run s) (budget p req.2))
    (d₀ : PPTCertificate M₀ WordInterface.empty (iSub 0))
    (hrep₀ : ∃ c₀ deg₀ : ℕ, ∀ (p : PPTParam n) q s (y : E 0 q × _), y ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty p.replyBound (((M₀ p.secParam
        p.corrupted).handle q).run s)) → ((iSub 0).reply q y.1).length ≤ ((d₀.codec p.secParam
        p.corrupted).enc s).length + c₀ * (p.secParam + ((iSub 0).request q).length + 1) ^ deg₀)
    {tail : (e : Fin m) → PPTCertificate (Mtail e) WordInterface.empty (iSub e.succ)}
    {c_t deg_t : ℕ} (htail : ∀ e : Fin m, StepPolyBounded (tail e) c_t deg_t) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (parFinDep fun j => Fin.cases (motive := fun j =>
      ℕ → Finset (Fin n) → Machine Cslib.OracleSpec.empty (E j)) M₀ Mtail j κ C))
      WordInterface.empty iE := by
  let d : (j : Fin (m + 1)) → PPTCertificate (SSDepMach M₀ Mtail j) WordInterface.empty (iSub j) :=
    Fin.cases (motive := _) d₀ tail
  obtain ⟨c₀, deg₀, hrep₀'⟩ := hrep₀
  obtain ⟨c_s, deg_s, hst₀⟩ := d₀.preserve_zeroReplyBound_poly
  let K : PPTParam n → List Bool → ℕ := fun p w => c₀ * (p.secParam + budget p w) ^ deg₀ +
    2 * c_s * (p.secParam + budget p w) ^ deg_s + 2 * c_t * (budget p w) ^ deg_t
  have hK : ComputableInPolyTime (fun x : PPTParam n × List Bool => K x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
    have hsec : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
        x.1.secParam + budget x.1 x.2) (encProd (encPPTParam n) encBits) encUnary := by
      realize_ppt
    have := (computable_const_mul_pow_unary c₀ deg₀).comp hsec
    have := (computable_const_mul_pow_unary (2 * c_s) deg_s).comp hsec
    have := (computable_const_mul_pow_unary (2 * c_t) deg_t).comp hbudget
    dsimp [K]
    realize_ppt
  exact a.isPPT_comp_of_steady_budget (parFinDepCert d) steady budget K hbudget hK sends
    (parFinDep_singleSlot_step d₀ hrep₀' hst₀ htail budget)

private theorem computable_finSum_unary {α : Type} {encIn : α ↪ List Bool} (k : ℕ)
    (f : Fin k → α → ℕ) (hf : ∀ j, ComputableInPolyTime (f j) encIn encUnary) :
    ComputableInPolyTime (fun a => ∑ j : Fin k, f j a) encIn encUnary := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact .const _
  | succ k ih =>
    rw [show (fun a => ∑ j : Fin (k + 1), f j a) = fun a => f 0 a + ∑ j : Fin k, f j.succ a from
      funext fun _ => Fin.sum_univ_succ _]
    have := hf 0
    have := ih (fun j => f j.succ) (fun j => hf j.succ)
    realize_ppt

/-- Lifts a steady request-cost bound for `ρ` through `pkgMultiHybridWrap` over
`WordPort.hetMultiNet net subNet`. -/
theorem isCostBounded_pkgMultiHybridWrap_hetMultiNet {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin (m + 1) → Type} (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NetQ NetR)
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (subNet : (j : Fin (m + 1)) → WordPort (NQ j) (NR j))
    (ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (budget : PPTParam n → List Bool → ℕ) (sends : ∀ p (req : (WordInterface.protocol party
      net).Channel × List Bool) (s : (ρ p.secParam p.corrupted).State), OracleComp.IsCostBounded
        (hetMultiPartyInterface subParty).requestCost (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s) (budget p req.2))
    (p : PPTParam n) (req : (WordInterface.protocol party (net.hetMultiNet subNet)).Channel ×
      List Bool) (s : (pkgMultiHybridWrap (fun (j : Fin (m + 1)) (r : NR j) =>
        (⟨j, r⟩ : Σ i, NR i)) (ρ p.secParam p.corrupted)).State) :
    OracleComp.IsCostBounded (depSessionInterface fun j => WordInterface.exec (subParty j)
      (subNet j)).requestCost (((pkgMultiHybridWrap (fun (j : Fin (m + 1)) (r : NR j) =>
        (⟨j, r⟩ : Σ i, NR i)) (ρ p.secParam p.corrupted)).handle ((WordInterface.protocol party
          (net.hetMultiNet subNet)).decodeQuery req.1 req.2)).run s)
      (budget p req.2 + budget p req.2.tail + (1 + ∑ j : Fin (m + 1),
        ((WordInterface.net (subNet j)).requestNormalize ()
          (dropDelimited req.2.tail)).length)) := by
  refine isCostBounded_pkgMultiHybridWrap_handle party subParty subNet _ (net.hetMultiNet subNet)
    (ρ p.secParam p.corrupted) _ req s (fun _ => (sends p (.inl (), req.2) s).mono
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (fun nq _ hdec => ?_)
      fun j sq _ hdec => ?_
  · cases hb : req.2.headD false <;> simp only [WordPort.hetMultiNet, WordPort.ofEquiv,
      Decoder.map, Decoder.mapEquiv, Equiv.symm, Equiv.coe_fn_mk, hb, Bool.false_eq_true,
      ↓reduceIte, Nat.succ_pos, ↓reduceDIte, reduceCtorEq] at hdec
    have hsend := sends p (.inr (), req.2.tail) s
    rw [show (WordInterface.protocol party net).decodeQuery (.inr ()) req.2.tail = .inr nq from
      congrArg Sum.inr (HetMultiNetQ.outer.inj hdec)] at hsend
    exact hsend.mono (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  · cases hb : req.2.headD false <;> simp only [WordPort.hetMultiNet, WordPort.ofEquiv,
      Decoder.map, Decoder.mapEquiv, Equiv.symm, Equiv.coe_fn_mk, hb, Bool.false_eq_true,
      ↓reduceIte, Nat.succ_pos, ↓reduceDIte, reduceCtorEq] at hdec
    obtain ⟨hj, hsq⟩ := HetMultiNetQ.sub.inj hdec
    cases hj.symm
    rw [← eq_of_heq hsq]
    exact ((Nat.succ_le_succ (Finset.single_le_sum (f := fun k => ((WordInterface.net
      (subNet k)).requestNormalize () (dropDelimited req.2.tail)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ((Decoder.finite (Fin (m + 1))).decode
        (undelimit req.2.tail))))).trans_eq (Nat.add_comm _ 1)).trans
      (Nat.le_add_left _ (budget p req.2 + budget p req.2.tail))

private theorem stepPolyBounded_routeCorrupt {c d : ℕ} {In Out NetQ NetR : Type}
    {M : ℕ → Finset (Fin n) → Machine Cslib.OracleSpec.empty (protocolSpec n In Out NetQ NetR)}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits
      (encFinite (Fin n))) {cert : PPTCertificate M WordInterface.empty
      (WordInterface.protocol party netPort)} (h : StepPolyBounded cert c d) {c₀ : ℕ}
    (hc₀ : (party.reply none).length ≤ c₀) :
    StepPolyBounded (cert.routeCorrupt hparty) (c + c₀ + 1) (d + 1) := fun p _ s _ hy =>
  have h' := h.mono (Nat.le_add_right c c₀ |>.trans (Nat.le_succ _)) (Nat.le_succ d) p
  routeCorrupt_step_bounds _ p.corrupted _ p.replyBound party netPort
    (fun s => ((cert.codec p.secParam p.corrupted).enc s).length)
    (fun L => (c + c₀ + 1) * (L + 1) ^ (d + 1)) (fun _ => Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d.succ_ne_zero) (Nat.succ_pos _))
    (by simpa using hc₀.trans (Nat.le_add_left c₀ c |>.trans (Nat.le_succ _))) hy
    (fun i x _ r s' hr => h' (.inl (i, x)) s (r, s') hr)
    fun bq _ r s' hr => h' (.inr bq) s (r, s') hr

private theorem singleSlot_subReqBound_poly {m n : ℕ} {SubIn SubOut : Fin (m + 1) → Type}
    {NQ₀ NR₀ : Type} {TailNQ TailNR : Fin m → Type}
    (subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (back₀ : WordPort NQ₀ NR₀) (tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)) :
    ComputableInPolyTime (fun w : List Bool => ∑ j : Fin (m + 1), ((WordInterface.net
      ((subParty j).sum (singleSlotPort back₀ tailBack j))).requestNormalize ()
        (dropDelimited w.tail)).length) encBits encUnary :=
  computable_finSum_unary (encIn := encBits) (m + 1) _ fun j => by
    have := (WordInterface.net ((subParty j).sum (singleSlotPort back₀ tailBack
      j))).computable_requestNormalize
    realize_ppt

/-- Certify PPT for `composeHetFamily ρ (singleSlotProto M₀ Mtail)` from steady `ρ`,
polynomial query budgets for `ρ`, a `PPTCertificate` on `M₀` with polynomial normalized
reply lengths, and uniform `StepPolyBounded` certificates on the tail protocols `Mtail`. -/
theorem hetSessionRouter_singleSlot_isPPT_comp {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {NQ₀ NR₀ : Type} {TailNQ TailNR : Fin m → Type}
    {ρ : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut}
    {M₀ : Protocol n (SubIn 0) (SubOut 0) NQ₀ NR₀}
    {Mtail : (e : Fin m) → Protocol n (SubIn e.succ) (SubOut e.succ) (TailNQ e) (TailNR e)}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin (m + 1)) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    {back₀ : WordPort NQ₀ NR₀} {tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)}
    (hsubParty : ∀ j, ComputableInPolyTime (fun w => ((subParty j).queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (certρ : PPTCertificate ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net)) (steadyρ : ∀ p b w,
      certρ.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ certρ.growth p w)
    (budget : PPTParam n → List Bool → ℕ) (hbudget : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => budget x.1 x.2) (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ p (req : (WordInterface.protocol party net).Channel × List Bool) s,
      OracleComp.IsCostBounded (hetMultiPartyInterface subParty).requestCost
        (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s) (budget p req.2))
    (d₀ : PPTCertificate M₀ WordInterface.empty (WordInterface.protocol (subParty 0) back₀))
    (hrep₀ : ∃ c₀ deg₀ : ℕ, ∀ (κ : ℕ) (C : Finset (Fin n)) (lim : ℕ) q s y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
        (((routeCorrupt C (M₀ κ C)).handle q).run s)) →
      ((WordInterface.protocol (subParty 0) ((subParty 0).sum back₀)).reply q y.1).length ≤
        c₀ * (κ + ((WordInterface.protocol (subParty 0)
          ((subParty 0).sum back₀)).request q).length + 1) ^ deg₀)
    {tail : (e : Fin m) → PPTCertificate (Mtail e) WordInterface.empty
      (WordInterface.protocol (subParty e.succ) (tailBack e))}
    {c_t deg_t : ℕ} (htail : ∀ e : Fin m, StepPolyBounded (tail e) c_t deg_t) :
    (composeHetFamily ρ (singleSlotProto M₀ Mtail)).IsPPT party
      (net.hetMultiNet fun j => (subParty j).sum (singleSlotPort back₀ tailBack j)) := by
  let subNet := fun j => (subParty j).sum (singleSlotPort back₀ tailBack j)
  have hsub' := (singleSlot_subReqBound_poly subParty back₀ tailBack).comp (.snd (encPPTParam n)
    encBits)
  let budget' : PPTParam n → List Bool → ℕ := fun p w => budget p w + budget p w.tail +
    (1 + ∑ j : Fin (m + 1),
      ((WordInterface.net (subNet j)).requestNormalize () (dropDelimited w.tail)).length)
  have hbudget' : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget' x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
    dsimp [budget']
    realize_ppt
  obtain ⟨c₀, deg₀, hrep₀'⟩ := hrep₀
  have hcomp := parFinDep_singleSlot_isPPT_comp (certρ.hetMultiHybridWrap subNet)
    (fun p b w => by
      simpa only [PPTCertificate.hetMultiHybridWrap_growth] using
        Nat.add_le_add (Nat.add_le_add (steadyρ _ _ _) (steadyρ _ _ _)) (steadyρ _ _ _))
    budget' hbudget' (isCostBounded_pkgMultiHybridWrap_hetMultiNet party net subParty subNet ρ
      budget sends) (PPTCertificate.routeCorrupt (hsubParty 0) d₀) ⟨c₀, deg₀, fun p q s y hy =>
        le_add_of_nonneg_of_le (Nat.zero_le _)
          (hrep₀' p.secParam p.corrupted p.replyBound q s y hy)⟩
    fun e => stepPolyBounded_routeCorrupt (hsubParty e.succ) (htail e) (Finset.le_sup
      (f := fun k : Fin m => ((subParty k.succ).reply none).length) (Finset.mem_univ e))
  refine Eq.subst (motive := fun P => Protocol.IsPPT P party (net.hetMultiNet subNet)) ?_ hcomp
  funext κ C
  congr 1
  dsimp only [hetSessionRouter]
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

end SingleSlotCompPPT

end Cslib.Crypto.Protocols.UC

end
