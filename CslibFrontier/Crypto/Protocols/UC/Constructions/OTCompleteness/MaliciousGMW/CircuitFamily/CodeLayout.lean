/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Layout
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Raw-Code GMW Wire-Layout Compilation and Word Ports for Circuit Families

Original library infrastructure (no cited external theorem) providing `κ`-independent binary word
ports and polynomial-time raw-code compilers for the `fAuthGMW`-hybrid malicious GMW wire layout
over growing `κ`-indexed families of De Morgan Boolean circuits
`C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)`.

Given a fixed party count `n`, an input width `wIn : ℕ`, and a serialized De Morgan circuit code
`code : Cslib.Complexity.CircuitCode` (`List (Boolean.Op × List ℕ) × List ℕ`), the compilers
`gmwCodeOutBase`, `gmwCodeCap`, `gmwCodeWireSpec`, `gmwCodePartyOpenWires`, and `gmwCodeSpecOp`
produce the exact wire-ID layout, topological wire specification, and per-party opening lists of
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/MaliciousGMW/Layout.lean` without
depending on `Fin` wire or circuit types.

## Model boundary and encoding choices

* **Fixed party count and word-port UC.** All word ports and polynomial-time certificates hold for a
  fixed constant party count `n` (`[NeZero n]` where a total `Fin n`-indexed `WordPort` or division
  by `n` to recover `wOut` is required), in this library's static-corruption, pull-based, uniform
  strict-PPT word-port UC model; no equivalence with interactive Turing machine UC ([Canetti2020])
  is claimed.
* **Uniformity premises and encodings.** Input width `wIn` is supplied in **unary** (`encUnary`)
  because compiling `gmwCodeWireSpec` enumerates all `n * wIn` input and barrier wires. Circuit
  codes use `Boolean.encCode` (unary `Boolean.Op.toNat` gate tags, framed little-endian **binary**
  `encNat` wire indices). Output wire IDs in `encGMWWireSpec n` and `gmwCodePartyOpenWires` use
  little-endian binary `encNat`, and `gmwCodeWireSpec` translates raw operand wire numbers using
  binary arithmetic so even malformed codes with large binary wire indices run in polynomial time.
  No `ComputableInPolyTime.of_finite` or `Decoder.finite` is used on wires, circuits, or gate
  operations (gate-tag dispatch branches directly on `Boolean.Op.toNat` via equality tests).
* **Public-interface agreement and reuse.** Exact agreement with `Layout.lean` goes strictly through
  its public equations (`gmwOutBase_eq`, `gmwZeroBarrier_eq`, `gmwCapVal_eq`, `gmwOutWire_bounds`,
  `gmwOutWire_sub_outBase`, `gmwWireSpec_eq`, `gmwPartyOpenWires_eq`, and `gmwSpecOp_eq`), and unary
  output-width computability is reused directly from `computable_wOut_of_code` in
  `CircuitFamily.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMWCircuitFamilyComposeNetQ`,
  `Cslib.Crypto.Protocols.UC.GMWCircuitFamilyComposeNetR`,
  `Cslib.Crypto.Protocols.UC.GMWCircuitFamilyRealQ`,
  `Cslib.Crypto.Protocols.UC.GMWCircuitFamilyRealR`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyComposeNetPort`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyRealNetPort`: `κ`-independent composed and routed
  real-network message types and binary word ports reusing `sfeFamilyPartyPort` and
  `authGMWIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.encGMWWireSpec`: framed binary encoding of
  `List (ℕ × AuthGMWWireOp n)`.
* `Cslib.Crypto.Protocols.UC.gmwCodeOutBase`, `Cslib.Crypto.Protocols.UC.gmwCodeCap`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyCap`, `Cslib.Crypto.Protocols.UC.gmwCodeWireSpec`,
  `Cslib.Crypto.Protocols.UC.gmwCodePartyOpenWires`, `Cslib.Crypto.Protocols.UC.gmwCodeSpecOp`:
  raw-code wire-layout, capacity, wire-specification, opening-list, and lookup compilers.

## Main results

* `Cslib.Crypto.Protocols.UC.length_gmwCircuitFamilyComposeNetPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_gmwCircuitFamilyRealNetPort_reply_le`: encoded reply-length
  bounds for the composed and routed real-network word ports.
* `Cslib.Crypto.Protocols.UC.gmwCodeOutBase_eq_gmwOutBase`,
  `Cslib.Crypto.Protocols.UC.gmwCodeCap_eq_gmwCapVal`,
  `Cslib.Crypto.Protocols.UC.gmwCircuitFamilyCap_eq_code`,
  `Cslib.Crypto.Protocols.UC.gmwCodeWireSpec_eq_gmwWireSpec`,
  `Cslib.Crypto.Protocols.UC.gmwCodePartyOpenWires_eq_gmwPartyOpenWires`,
  `Cslib.Crypto.Protocols.UC.gmwCodeSpecOp_eq_gmwSpecOp`,
  `Cslib.Crypto.Protocols.UC.length_gmwCodePartyOpenWires`: exact agreement with the typed layout
  and opening-list length.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodeOutBase`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodeCap`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodeWireSpec`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodePartyOpenWires`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCodeSpecOp`: compositional polynomial-time
  certificates for the raw-code compilers.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_wOut`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_size_unary`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_size`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamilyCap_unary`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamilyCap`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_wireSpec`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_partyOpenWires`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_gmwCircuitFamily_specOp`: uniform circuit-family
  polynomial-time certificates (binary for output width, paired with `computable_wOut_of_code` for
  unary; both unary and binary for gate count and capacity).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Turing.MultiTapeTM
open Cslib.Complexity (CircuitCode)

/-! ### `κ`-independent binary word ports -/

/-- Unrouted network query type of a circuit-family GMW hybrid protocol composed with
`fAuthGMWWord` (trivial `Unit` outer channel plus the routed `fAuthGMW` network). -/
abbrev GMWCircuitFamilyComposeNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)

/-- Unrouted network reply type of a circuit-family GMW hybrid protocol composed with
`fAuthGMWWord`. -/
abbrev GMWCircuitFamilyComposeNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)

/-- Routed real-network query type for circuit-family malicious GMW over `List Bool` SFE inputs. -/
abbrev GMWCircuitFamilyRealQ (n : ℕ) : Type :=
  RoutedNetQ n (SFEInput (List Bool)) (GMWCircuitFamilyComposeNetQ n)

/-- Routed real-network reply type for circuit-family malicious GMW over `List Bool` SFE outputs. -/
abbrev GMWCircuitFamilyRealR (n : ℕ) : Type :=
  RoutedNetR (SFEOutput (List Bool)) (GMWCircuitFamilyComposeNetR n)

/-- Total binary word port for the composed network channel `GMWCircuitFamilyComposeNetQ n` /
`GMWCircuitFamilyComposeNetR n` (`[NeZero n]`), tagging `Unit` (empty word) against
`authGMWIdealNetPort n` via `WordPort.sum`. -/
abbrev gmwCircuitFamilyComposeNetPort (n : ℕ) [NeZero n] :
    WordPort (GMWCircuitFamilyComposeNetQ n) (GMWCircuitFamilyComposeNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWIdealNetPort n)

/-- Total binary routed real-network word port for circuit-family malicious GMW (`[NeZero n]`),
combining `sfeFamilyPartyPort n` with `gmwCircuitFamilyComposeNetPort n` via `WordPort.sum`. -/
abbrev gmwCircuitFamilyRealNetPort (n : ℕ) [NeZero n] :
    WordPort (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n) :=
  WordPort.sum (sfeFamilyPartyPort n) (gmwCircuitFamilyComposeNetPort n)

/-- Every reply of `gmwCircuitFamilyComposeNetPort n` encodes in at most `3 * n + 13` bits,
independently of `κ` and the circuit capacity. -/
theorem length_gmwCircuitFamilyComposeNetPort_reply_le (n : ℕ) [NeZero n]
    (r : GMWCircuitFamilyComposeNetR n) :
    ((gmwCircuitFamilyComposeNetPort n).reply r).length ≤ 3 * n + 13 := by
  rcases r with ⟨⟩ | rSub
  · simp [gmwCircuitFamilyComposeNetPort, WordPort.sum, WordPort.ofDecoder]
  · have h := length_authGMWIdealNetPort_reply_le n rSub
    dsimp only [authGMWDummyReplyBound, authGMWBackReplyBound] at h
    enc_len [gmwCircuitFamilyComposeNetPort, WordPort.sum] at h ⊢

/-- Any reply of `gmwCircuitFamilyRealNetPort n` whose party-output payload (if any) has length at
most `B` encodes in at most `max (B + 3) (3 * n + 14)` bits. -/
theorem length_gmwCircuitFamilyRealNetPort_reply_le (n : ℕ) [NeZero n]
    (r : GMWCircuitFamilyRealR n) {B : ℕ}
    (hB : ∀ v, r = .inl (some (.output v)) → v.length ≤ B) :
    ((gmwCircuitFamilyRealNetPort n).reply r).length ≤ max (B + 3) (3 * n + 14) := by
  rcases r with rP | rC
  · have hP := length_sfeFamilyPartyPort_reply n rP
    rcases rP with _ | (v | _)
    · enc_len [gmwCircuitFamilyRealNetPort, WordPort.sum] at hP ⊢
    · have hv := hB v rfl
      enc_len [gmwCircuitFamilyRealNetPort, WordPort.sum] at hP ⊢
    · enc_len [gmwCircuitFamilyRealNetPort, WordPort.sum] at hP ⊢
  · have hC := length_gmwCircuitFamilyComposeNetPort_reply_le n rC
    enc_len [gmwCircuitFamilyRealNetPort, WordPort.sum] at hC ⊢

/-- Framed binary encoding of a GMW wire specification `List (ℕ × AuthGMWWireOp n)`: each framed
entry pairs a framed little-endian **binary** `encNat` wire ID with `encAuthGMWWireOp n` (unary
`Fin n` owner or tagged binary-indexed gate operation). -/
abbrev encGMWWireSpec (n : ℕ) : List (ℕ × AuthGMWWireOp n) ↪ List Bool :=
  encList (encProd encNat (encAuthGMWWireOp n))

/-! ### Raw-code wire-layout and specification compilers -/

/-- Starting wire ID for masked circuit output wires computed from a raw `CircuitCode`:
`2 * (n * wIn) + 2 + 3 * code.1.length`. -/
@[expose] def gmwCodeOutBase (n wIn : ℕ) (code : CircuitCode) : ℕ :=
  2 * (n * wIn) + 2 + 3 * code.1.length

/-- Wire-ID capacity computed from a raw `CircuitCode`: `gmwCodeOutBase n wIn code + code.2.length`.
-/
@[expose] def gmwCodeCap (n wIn : ℕ) (code : CircuitCode) : ℕ :=
  gmwCodeOutBase n wIn code + code.2.length

/-- Wire-ID capacity schedule `κ ↦ gmwCapVal n (wIn κ) (wOut κ) (C κ)` of a `κ`-indexed family of
De Morgan Boolean circuits. -/
@[expose] def gmwCircuitFamilyCap (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ) : ℕ :=
  gmwCapVal n (wIn κ) (wOut κ) (C κ)

/-- Compile the topological `(wireId, wireOp)` specification directly from party count `n`, input
width `wIn`, and a raw De Morgan circuit code `code`, matching `gmwWireSpec` on `C.code`. Input
wires are emitted in row-major order `owner.val * wIn + k` (matching `finProdFinEquiv`), followed
by the `n * wIn + 2` input-completeness barrier wires, `1` entry per `.const`/`.not`/`.and` gate
and `3` entries per `.or` gate (missing operand entries default to `0`), and masked output wires.
-/
@[expose] def gmwCodeWireSpec (n wIn : ℕ) (code : CircuitCode) :
    List (ℕ × AuthGMWWireOp n) :=
  let mIn := n * wIn
  let zb := 2 * mIn + 1
  let gateBase := 2 * mIn + 2
  let wireId (raw : ℕ) : ℕ :=
    if raw < mIn then raw else gateBase + 3 * (raw - mIn) + 2
  let inSpec : List (ℕ × AuthGMWWireOp n) :=
    (List.finRange n).flatMap fun owner =>
      (List.range wIn).map fun k => (owner.val * wIn + k, .input owner)
  let barSpec : List (ℕ × AuthGMWWireOp n) :=
    (mIn, .gate (.const false)) ::
      (List.range mIn).map (fun t => (mIn + (t + 1), .gate (.xor (mIn + t) t))) ++
      [(zb, .gate (.xor (mIn + mIn) (mIn + mIn)))]
  let gateSpec : List (ℕ × AuthGMWWireOp n) :=
    (List.range code.1.length).flatMap fun k =>
      let g := code.1.getD k (.const false, [])
      let base := gateBase + 3 * k
      let u₁ := wireId (g.2.getD 0 0)
      let u₂ := wireId (g.2.getD 1 0)
      match g.1 with
      | .const b => [(base + 2, .gate (.const b))]
      | .not => [(base + 2, .gate (.not u₁))]
      | .and => [(base + 2, .gate (.and u₁ u₂))]
      | .or =>
        [(base, .gate (.xor u₁ u₂)),
         (base + 1, .gate (.and u₁ u₂)),
         (base + 2, .gate (.xor base (base + 1)))]
  let outBase := gmwCodeOutBase n wIn code
  let outSpec : List (ℕ × AuthGMWWireOp n) :=
    (List.range code.2.length).map fun u =>
      (outBase + u, .gate (.xor (wireId (code.2.getD u 0)) zb))
  inSpec ++ barSpec ++ gateSpec ++ outSpec

/-- Compile the list of wires opened to party `i` directly from `wIn` and a raw `CircuitCode`: the
zero-barrier wire `2 * (n * wIn) + 1` followed by party `i`'s `code.2.length / n` masked output
wires in row-major order. -/
@[expose] def gmwCodePartyOpenWires (n wIn : ℕ) (code : CircuitCode) (i : Fin n) : List ℕ :=
  let wOut := code.2.length / n
  let outBase := gmwCodeOutBase n wIn code
  (2 * (n * wIn) + 1) :: (List.range wOut).map fun j => outBase + (i.val * wOut + j)

/-- Look up the wire operation prescribed for wire `w` in `gmwCodeWireSpec n wIn code`. -/
@[expose] def gmwCodeSpecOp (n wIn : ℕ) (code : CircuitCode) (w : ℕ) :
    Option (AuthGMWWireOp n) :=
  ((gmwCodeWireSpec n wIn code).find? (·.1 == w)).map Prod.snd

/-- Exact length of `gmwCodePartyOpenWires n wIn code i`. -/
@[simp] theorem length_gmwCodePartyOpenWires (n wIn : ℕ) (code : CircuitCode) (i : Fin n) :
    (gmwCodePartyOpenWires n wIn code i).length = code.2.length / n + 1 := by
  simp [gmwCodePartyOpenWires]

/-! ### Exact agreement with `MaliciousGMW.Layout` -/

/-- `gmwCodeOutBase` on `C.code` equals `gmwOutBase n wIn C`. -/
theorem gmwCodeOutBase_eq_gmwOutBase (n wIn : ℕ) {mOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) mOut) :
    gmwCodeOutBase n wIn C.code = gmwOutBase n wIn C := by
  rw [gmwCodeOutBase, Circuit.length_code_fst, gmwOutBase_eq]

/-- `gmwCodeCap` on `C.code` equals `gmwCapVal n wIn wOut C`. -/
theorem gmwCodeCap_eq_gmwCapVal (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    gmwCodeCap n wIn C.code = gmwCapVal n wIn wOut C := by
  rw [gmwCodeCap, gmwCodeOutBase_eq_gmwOutBase, gmwCapVal_eq]
  simp only [Circuit.code, List.length_ofFn]

/-- `gmwCircuitFamilyCap` evaluates to `gmwCodeCap` on `(C κ).code`. -/
theorem gmwCircuitFamilyCap_eq_code (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ : ℕ) :
    gmwCircuitFamilyCap n wIn wOut C κ = gmwCodeCap n (wIn κ) (C κ).code :=
  (gmwCodeCap_eq_gmwCapVal n (wIn κ) (wOut κ) (C κ)).symm

private theorem codeInSpec_eq (n wIn : ℕ) :
    ((List.finRange n).flatMap fun owner =>
      (List.range wIn).map fun k => (owner.val * wIn + k, AuthGMWWireOp.input owner)) =
      (List.finRange (n * wIn)).map fun u =>
        (u.val, AuthGMWWireOp.input (finProdFinEquiv.symm u).1) := by
  have hrow : ∀ owner : Fin n,
      (List.range wIn).map (fun k => (owner.val * wIn + k, AuthGMWWireOp.input owner)) =
        List.ofFn (fun k : Fin wIn =>
          ((finProdFinEquiv (owner, k)).val, AuthGMWWireOp.input owner)) := fun owner => by
    refine List.ext_getElem (by simp) fun k _ _ => ?_
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp_rw [hrow]
  rw [List.flatMap_ofFn_prod, List.ofFn_eq_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [Prod.mk.eta, Equiv.apply_symm_apply]

/-- On the serialized code `C.code` of any typed De Morgan circuit, `gmwCodeWireSpec` agrees
exactly with `gmwWireSpec`. -/
theorem gmwCodeWireSpec_eq_gmwWireSpec (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    gmwCodeWireSpec n wIn C.code = gmwWireSpec n wIn wOut C := by
  rw [gmwWireSpec_eq]
  dsimp only [gmwCodeWireSpec]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (codeInSpec_eq n wIn) ?_) ?_) ?_
  · rw [← List.map_coe_finRange_eq_range, List.map_map, gmwZeroBarrier_eq]
    rfl
  · rw [Circuit.length_code_fst, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun k _ => ?_
    have hget : C.code.1.getD k.val (.const false, []) = (C.program.lines k).code :=
      Program.getD_code C.program k (.const false, [])
    rw [hget]
    rcases C.program.lines k with ⟨op, ws⟩
    cases op with
    | const _ => rfl
    | not =>
      cases h0 : ws 0 <;> simp [Line.code, List.getD_eq_getElem?_getD, h0, Fin.is_lt]
    | and | or =>
      cases h0 : ws 0 <;> cases h1 : ws 1 <;>
        simp [Line.code, List.getD_eq_getElem?_getD, h0, h1, Fin.is_lt]
  · rw [gmwCodeOutBase_eq_gmwOutBase, gmwZeroBarrier_eq]
    refine List.ext_getElem (by simp [Circuit.code]) fun u hu _ => ?_
    simp only [Circuit.code, List.length_map, List.length_range, List.length_ofFn] at hu
    cases h : C.outputs ⟨u, hu⟩ <;>
      simp [Circuit.code, List.getD_eq_getElem?_getD, hu, h, Fin.is_lt]

/-- On the serialized code `C.code` of any typed De Morgan circuit, `gmwCodePartyOpenWires` agrees
exactly with `gmwPartyOpenWires` for every party `i : Fin n`. -/
theorem gmwCodePartyOpenWires_eq_gmwPartyOpenWires (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) :
    gmwCodePartyOpenWires n wIn C.code i = gmwPartyOpenWires n wIn wOut C i := by
  have hlen : C.code.2.length / n = wOut := by
    simp only [Circuit.code, List.length_ofFn, Nat.mul_div_right _ i.pos]
  rw [gmwCodePartyOpenWires, gmwPartyOpenWires_eq, hlen, gmwCodeOutBase_eq_gmwOutBase,
    gmwZeroBarrier_eq]
  dsimp only
  congr 1
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.length_map, List.length_range] at hj
  have hle := (gmwOutWire_bounds n wIn wOut C i ⟨j, hj⟩).1
  have hsub := gmwOutWire_sub_outBase n wIn wOut C i ⟨j, hj⟩
  have hval : (finProdFinEquiv (i, (⟨j, hj⟩ : Fin wOut))).val = i.val * wOut + j := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.cast_mk]
  omega

/-- On the serialized code `C.code` of any typed De Morgan circuit, `gmwCodeSpecOp` agrees exactly
with `gmwSpecOp` at every wire ID `w`. -/
theorem gmwCodeSpecOp_eq_gmwSpecOp (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (w : ℕ) :
    gmwCodeSpecOp n wIn C.code w = gmwSpecOp n wIn wOut C w := by
  rw [gmwCodeSpecOp, gmwCodeWireSpec_eq_gmwWireSpec, gmwSpecOp_eq]

/-! ### Polynomial-time certificates -/

section PolyTime

open ComputableInPolyTime

private abbrev encGateSum : (Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)))) ↪ List Bool :=
  encSum encBool (encSum encNat (encSum (encProd encNat encNat) (encProd encNat encNat)))

private theorem computable_wireOp_of_gateSum (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → AuthGMWGateOp} {s : γ → Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)))}
    (hgs : ∀ a, authGMWGateOpEquiv (g a) = s a)
    (hs : ComputableInPolyTime s encIn encGateSum) :
    ComputableInPolyTime (fun a => (AuthGMWWireOp.gate (g a) : AuthGMWWireOp n))
      encIn (encAuthGMWWireOp n) :=
  (computable_authGMWWireOp_gate n).comp (hs.of_enc_eq fun a => by
    simp only [encAuthGMWGateOp, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hgs])

private theorem computable_wireOp_xor (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {u v : γ → ℕ} (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => (AuthGMWWireOp.gate (.xor (u a) (v a)) : AuthGMWWireOp n))
      encIn (encAuthGMWWireOp n) :=
  computable_wireOp_of_gateSum n (s := fun a => .inr (.inr (.inl (u a, v a))))
    (fun _ => rfl) (by realize_ppt)

private theorem computable_wireOp_and (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {u v : γ → ℕ} (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => (AuthGMWWireOp.gate (.and (u a) (v a)) : AuthGMWWireOp n))
      encIn (encAuthGMWWireOp n) :=
  computable_wireOp_of_gateSum n (s := fun a => .inr (.inr (.inr (u a, v a))))
    (fun _ => rfl) (by realize_ppt)

private theorem computable_rawWireId {γ : Type} {encIn : γ ↪ List Bool}
    {mIn raw : γ → ℕ} (hm : ComputableInPolyTime mIn encIn encNat)
    (hraw : ComputableInPolyTime raw encIn encNat) :
    ComputableInPolyTime
      (fun a => if raw a < mIn a then raw a else 2 * mIn a + 2 + 3 * (raw a - mIn a) + 2)
      encIn encNat := by
  have hgate : ComputableInPolyTime
      (fun a => 2 * mIn a + 2 + 3 * (raw a - mIn a) + 2) encIn encNat := by
    realize_ppt
  exact (binary_lt' hraw hm).ite_decide hraw hgate

/-- Computing `gmwCodeOutBase n` in unary from a unary input width and a `Boolean.encCode` circuit
code is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_gmwCodeOutBase (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => gmwCodeOutBase n (wIn a) (code a)) encIn encUnary := by
  have hgates := hcode.fst'
  dsimp only [gmwCodeOutBase]
  realize_ppt

/-- Computing `gmwCodeCap n` in unary from a unary input width and a `Boolean.encCode` circuit code
is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_gmwCodeCap (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => gmwCodeCap n (wIn a) (code a)) encIn encUnary := by
  have hbase := computableInPolyTime_gmwCodeOutBase n hwIn hcode
  have houts := hcode.snd'
  dsimp only [gmwCodeCap]
  realize_ppt

private theorem computable_codeGateLine (n : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {mIn base : γ → ℕ} {g : γ → Boolean.Op × List ℕ}
    (hm : ComputableInPolyTime mIn encIn encNat)
    (hb : ComputableInPolyTime base encIn encNat)
    (hg : ComputableInPolyTime g encIn Boolean.encGate) :
    ComputableInPolyTime
      (fun a =>
        let wireId (raw : ℕ) : ℕ :=
          if raw < mIn a then raw else 2 * mIn a + 2 + 3 * (raw - mIn a) + 2
        let u₁ := wireId ((g a).2.getD 0 0)
        let u₂ := wireId ((g a).2.getD 1 0)
        match (g a).1 with
        | .const b => [(base a + 2, AuthGMWWireOp.gate (.const b))]
        | .not => [(base a + 2, .gate (.not u₁))]
        | .and => [(base a + 2, .gate (.and u₁ u₂))]
        | .or =>
          [(base a, .gate (.xor u₁ u₂)),
           (base a + 1, .gate (.and u₁ u₂)),
           (base a + 2, .gate (.xor (base a) (base a + 1)))])
      encIn (encGMWWireSpec n) := by
  have hb1 := binary_add' hb (const 1)
  have hb2 := binary_add' hb (const 2)
  let u1 (a : γ) : ℕ :=
    if (g a).2.getD 0 0 < mIn a then (g a).2.getD 0 0
    else 2 * mIn a + 2 + 3 * ((g a).2.getD 0 0 - mIn a) + 2
  have hu1 : ComputableInPolyTime u1 encIn encNat :=
    computable_rawWireId hm (listGetDWithInput hg.snd' (const 0) 0)
  have hu2 := computable_rawWireId hm (listGetDWithInput hg.snd' (const 1) 0)
  have hnot := computable_wireOp_of_gateSum n (s := fun a => .inr (.inl (u1 a)))
    (g := fun a => .not (u1 a)) (fun _ => rfl) (by realize_ppt)
  have htag : ComputableInPolyTime (fun a => (g a).1.toNat) encIn encUnary :=
    hg.fst'.of_enc_eq fun _ => rfl
  let sing {w : γ → ℕ} {op : γ → AuthGMWWireOp n}
      (hw : ComputableInPolyTime w encIn encNat)
      (hop : ComputableInPolyTime op encIn (encAuthGMWWireOp n)) :=
    cons' (hw.prod hop) (const [])
  have hor := cons' (hb.prod (computable_wireOp_xor n hu1 hu2))
    (cons' (hb1.prod (computable_wireOp_and n hu1 hu2))
      (sing hb2 (computable_wireOp_xor n hb hb1)))
  refine ((htag.decide_eq' (const 0)).ite' (sing hb2 (const (.gate (.const false))))
    ((htag.decide_eq' (const 1)).ite' (sing hb2 (const (.gate (.const true))))
      ((htag.decide_eq' (const 2)).ite' (sing hb2 hnot)
        ((htag.decide_eq' (const 3)).ite' (sing hb2 (computable_wireOp_and n hu1 hu2))
          hor)))).of_enc_eq fun a => congrArg (encGMWWireSpec n) ?_
  rcases (g a).1 with (_ | _) | _ | _ | _ <;> rfl

/-- Compiling `gmwCodeWireSpec n` from a unary input width and a `Boolean.encCode` circuit code is
polynomial-time, outputting `encGMWWireSpec n` (binary wire IDs, no `of_finite` on wires, circuits,
or gate tags). -/
@[fun_prop] theorem computableInPolyTime_gmwCodeWireSpec (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode) :
    ComputableInPolyTime (fun a => gmwCodeWireSpec n (wIn a) (code a))
      encIn (encGMWWireSpec n) := by
  have hmU : ComputableInPolyTime (fun a => n * wIn a) encIn encUnary := by realize_ppt
  have hmB : ComputableInPolyTime (fun a => n * wIn a) encIn encNat := unary_to_binary.comp hmU
  have hzbB : ComputableInPolyTime (fun a => 2 * (n * wIn a) + 1) encIn encNat := by realize_ppt
  have hfst := fst encIn encUnary
  have hsnd := snd encIn encUnary
  have hsndB : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encProd encIn encUnary) encNat :=
    unary_to_binary.comp hsnd
  have hmP : ComputableInPolyTime (fun p : γ × ℕ => n * wIn p.1) (encProd encIn encUnary) encNat :=
    hmB.comp hfst
  have hin : ComputableInPolyTime (fun a => (List.finRange n).flatMap fun owner =>
      (List.range (wIn a)).map fun k => (owner.val * wIn a + k, AuthGMWWireOp.input owner))
      encIn (encGMWWireSpec n) :=
    flatMapConst (List.finRange n) fun owner _ =>
      listTabulate (g := fun a k => (owner.val * wIn a + k, AuthGMWWireOp.input owner)) hwIn <|
        (unary_to_binary.comp (unary_add' (unary_mul' (const owner.val) (hwIn.comp hfst))
          hsnd)).prod (const (AuthGMWWireOp.input owner))
  have hbarMid := listTabulate
    (g := fun a t => (n * wIn a + (t + 1), AuthGMWWireOp.gate (.xor (n * wIn a + t) t))) hmU <|
    (binary_add' hmP (binary_add' hsndB (const 1))).prod
      (computable_wireOp_xor n (binary_add' hmP hsndB) hsndB)
  have hbar := listAppend'
    (cons' (hmB.prod (const (AuthGMWWireOp.gate (.const false)))) hbarMid)
    (cons' (hzbB.prod (computable_wireOp_xor n (binary_add' hmB hmB) (binary_add' hmB hmB)))
      (const []))
  have hgatesP : ComputableInPolyTime (fun p : γ × ℕ => (code p.1).1)
      (encProd encIn encUnary) (encList Boolean.encGate) := hcode.fst'.comp hfst
  have houtBaseB : ComputableInPolyTime (fun p : γ × ℕ => gmwCodeOutBase n (wIn p.1) (code p.1))
      (encProd encIn encUnary) encNat :=
    (unary_to_binary.comp (computableInPolyTime_gmwCodeOutBase n hwIn hcode)).comp hfst
  have houtsP : ComputableInPolyTime (fun p : γ × ℕ => (code p.1).2)
      (encProd encIn encUnary) (encList encNat) := hcode.snd'.comp hfst
  have hzbP : ComputableInPolyTime (fun p : γ × ℕ => 2 * (n * wIn p.1) + 1)
      (encProd encIn encUnary) encNat := hzbB.comp hfst
  refine listAppend' (listAppend' (listAppend' hin hbar) ?_) ?_
  · exact flatMapWithInput (range.comp (length_list' hcode.fst')) <|
      computable_codeGateLine n hmP
        (binary_add' (binary_add' (binary_mul' (const 2) hmP) (const 2))
          (binary_mul' (const 3) hsndB))
        (listGetDWithInput hgatesP hsnd (.const false, []))
  · exact listTabulate (length_list' hcode.snd') <|
      (binary_add' houtBaseB hsndB).prod
        (computable_wireOp_xor n
          (computable_rawWireId hmP (listGetDWithInput houtsP hsnd 0)) hzbP)

/-- Compiling `gmwCodePartyOpenWires n` from a unary input width, a `Boolean.encCode` circuit code,
and a unary `Fin n` party index is polynomial-time, outputting framed binary `encNat` wire IDs. -/
@[fun_prop] theorem computableInPolyTime_gmwCodePartyOpenWires (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode} {i : γ → Fin n}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => gmwCodePartyOpenWires n (wIn a) (code a) (i a))
      encIn (encList encNat) := by
  have houts := hcode.snd'
  have hwOut : ComputableInPolyTime (fun a => (code a).2.length / n) encIn encUnary :=
    (unary_div_const n).comp (by realize_ppt)
  have hbase := computableInPolyTime_gmwCodeOutBase n hwIn hcode
  have hzb : ComputableInPolyTime (fun a => 2 * (n * wIn a) + 1) encIn encNat :=
    unary_to_binary.comp (by realize_ppt)
  have hfst := fst encIn encUnary
  have htail := listTabulate
    (g := fun a j => gmwCodeOutBase n (wIn a) (code a) +
      ((i a).val * ((code a).2.length / n) + j)) hwOut <| unary_to_binary.comp <|
    unary_add' (hbase.comp hfst)
      (unary_add' (unary_mul' ((finVal hi).comp hfst) (hwOut.comp hfst)) (snd encIn encUnary))
  exact cons' hzb htail

/-- Looking up `gmwCodeSpecOp n` at a binary-encoded wire ID `w` from a unary input width and a
`Boolean.encCode` circuit code is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_gmwCodeSpecOp (n : ℕ) {γ : Type}
    {encIn : γ ↪ List Bool} {wIn : γ → ℕ} {code : γ → CircuitCode} {w : γ → ℕ}
    (hwIn : ComputableInPolyTime wIn encIn encUnary)
    (hcode : ComputableInPolyTime code encIn Boolean.encCode)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => gmwCodeSpecOp n (wIn a) (code a) (w a))
      encIn (encSilentOption (encAuthGMWWireOp n)) := by
  have hspec := computableInPolyTime_gmwCodeWireSpec n hwIn hcode
  have hfind := findWithInput (test := fun a (p : ℕ × AuthGMWWireOp n) => p.1 == w a) hspec
    (ComputableInPolyTime.beq (snd encIn (encProd encNat (encAuthGMWWireOp n))).fst'
      (by realize_ppt))
  exact optionMapWithInput hfind (by realize_ppt)

/-! ### Circuit-family uniformity certificates -/

/-- For fixed `n ≥ 1` (`[NeZero n]`), the per-party output width `wOut` of a polynomial-time
uniform circuit family is computable in polynomial time from unary `κ` to binary `encNat` (the
unary-output counterpart is `computable_wOut_of_code`). -/
theorem computableInPolyTime_gmwCircuitFamily_wOut (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime wOut encUnary encNat :=
  unary_to_binary.comp (computable_wOut_of_code n hC)

/-- The gate count `κ ↦ (C κ).size` of a polynomial-time uniform circuit family is computable in
polynomial time from unary `κ` to unary `encUnary`. -/
theorem computableInPolyTime_gmwCircuitFamily_size_unary {n : ℕ} {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (fun κ => (C κ).size) encUnary encUnary :=
  (length_list' hC.fst').of_enc_eq fun κ => congrArg encUnary (Circuit.length_code_fst (C κ)).symm

/-- The gate count `κ ↦ (C κ).size` of a polynomial-time uniform circuit family is computable in
polynomial time from unary `κ` to binary `encNat`. -/
theorem computableInPolyTime_gmwCircuitFamily_size {n : ℕ} {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (fun κ => (C κ).size) encUnary encNat :=
  unary_to_binary.comp (computableInPolyTime_gmwCircuitFamily_size_unary hC)

/-- The wire-ID capacity schedule `gmwCircuitFamilyCap n wIn wOut C` is computable in polynomial
time from unary `κ` to unary `encUnary` whenever `wIn` is unary-to-unary and `κ ↦ (C κ).code` is
polynomial-time computable. -/
theorem computableInPolyTime_gmwCircuitFamilyCap_unary (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (gmwCircuitFamilyCap n wIn wOut C) encUnary encUnary :=
  (computableInPolyTime_gmwCodeCap n hwIn hC).of_enc_eq fun κ =>
    congrArg encUnary (gmwCircuitFamilyCap_eq_code n wIn wOut C κ)

/-- The wire-ID capacity schedule `gmwCircuitFamilyCap n wIn wOut C` is computable in polynomial
time from unary `κ` to binary `encNat` (directly discharging `fAuthGMWWord_isPPT`). -/
theorem computableInPolyTime_gmwCircuitFamilyCap (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (gmwCircuitFamilyCap n wIn wOut C) encUnary encNat :=
  unary_to_binary.comp (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC)

/-- For a uniform circuit family with unary-computable `wIn`, compiling the typed
`gmwWireSpec n (wIn κ) (wOut κ) (C κ)` from unary `κ` is polynomial-time. -/
theorem computableInPolyTime_gmwCircuitFamily_wireSpec (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (fun κ => gmwWireSpec n (wIn κ) (wOut κ) (C κ))
      encUnary (encGMWWireSpec n) :=
  (computableInPolyTime_gmwCodeWireSpec n hwIn hC).of_enc_eq fun κ =>
    congrArg (encGMWWireSpec n) (gmwCodeWireSpec_eq_gmwWireSpec n (wIn κ) (wOut κ) (C κ)).symm

/-- For a uniform circuit family with unary-computable `wIn`, compiling
`gmwPartyOpenWires n (wIn κ) (wOut κ) (C κ) i` from `(κ, i)` (unary `κ`, unary `Fin n` index `i`)
is polynomial-time. -/
theorem computableInPolyTime_gmwCircuitFamily_partyOpenWires (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime
      (fun p : ℕ × Fin n => gmwPartyOpenWires n (wIn p.1) (wOut p.1) (C p.1) p.2)
      (encProd encUnary (encFinEnum (Fin n))) (encList encNat) := by
  have h : ComputableInPolyTime
      (fun p : ℕ × Fin n => gmwCodePartyOpenWires n (wIn p.1) (C p.1).code p.2)
      (encProd encUnary (encFinEnum (Fin n))) (encList encNat) := by
    realize_ppt
  exact h.of_enc_eq fun ⟨κ, i⟩ => congrArg (encList encNat)
    (gmwCodePartyOpenWires_eq_gmwPartyOpenWires n (wIn κ) (wOut κ) (C κ) i).symm

/-- For a uniform circuit family with unary-computable `wIn`, evaluating
`gmwSpecOp n (wIn κ) (wOut κ) (C κ) w` from `(κ, w)` (unary `κ`, binary `encNat` wire ID `w`) is
polynomial-time. -/
theorem computableInPolyTime_gmwCircuitFamily_specOp (n : ℕ) {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => gmwSpecOp n (wIn p.1) (wOut p.1) (C p.1) p.2)
      (encProd encUnary encNat) (encSilentOption (encAuthGMWWireOp n)) := by
  have h : ComputableInPolyTime
      (fun p : ℕ × ℕ => gmwCodeSpecOp n (wIn p.1) (C p.1).code p.2)
      (encProd encUnary encNat) (encSilentOption (encAuthGMWWireOp n)) := by
    realize_ppt
  exact h.of_enc_eq fun ⟨κ, w⟩ => congrArg (encSilentOption (encAuthGMWWireOp n))
    (gmwCodeSpecOp_eq_gmwSpecOp n (wIn κ) (wOut κ) (C κ) w).symm

end PolyTime

end Cslib.Crypto.Protocols.UC

end
