/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.Core
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Uniform Strict-PPT Party-Swap Transport for Directional Commitment (`embedPair 1 0`)

Constructs and certifies the party-swap adapters `hComPairSwapSim`, `swapPartyEnvMachine`,
`swapRelay`, and `swapCorruptAdv`, proving strict-PPT transport from `fHComWord 0 cap` to
`fHComWord 1 cap` (#1212).

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and
`CslibFrontier/Crypto/Protocols/UC/RuntimeConcrete.lean`), with zero computational hardness
assumptions (no equivalence with interactive Turing machine UC [Canetti2020] is claimed):

* `swapHComRoutedQ`, `hComPairSwapSim`, `swapPartyEnvMachine`, `swapRelay`, and `swapCorruptAdv`
  permute the two party indices `0 ↔ 1` over `hcomPartyPort = WordPort.party hcomIn` across
  static corruptions, environment queries, and routed network calls.
* All execution equivalences (`eval_exec_embedPair_swap_general`,
  `eval_exec_embedPair_swap_compSim`, `eval_exec_embedPair_swap_hComPairSim_eq`) establish exact
  `0`-error identity of evaluated output distributions for arbitrary `cap : ℕ → ℕ` without
  hardness assumptions.
* `hCom0_embedPair_dummyWitness`, `hCom0_embedPair_emulatesOn`, and
  `hCom0_embedPair_fHComWord_emulatesOn` lift realizations between uncapped `Profile.all` source
  and target profiles over any total polynomial-time `control : WordPort Q R` (#10521); two-session
  composition via `hCom2Hybrid` is left to downstream modules (#1212, #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.swapHComRoutedQ`: swaps party indices `0 ↔ 1` on `RoutedNetQ 2`.
* `Cslib.Crypto.Protocols.UC.hComPairSwapSim`: simulator adapter across `embedPair 1 0`.
* `Cslib.Crypto.Protocols.UC.swapPartyEnvMachine`: stateless execution wrapper swapping `0 ↔ 1`.
* `Cslib.Crypto.Protocols.UC.swapRelay`: stateless routed-network relay swapping `0 ↔ 1`.
* `Cslib.Crypto.Protocols.UC.swapCorruptAdv`: adversary wrapper permuting static corruptions.

## Main results

* `Cslib.Crypto.Protocols.UC.swapHComRoutedQ_involutive`: involution law for `swapHComRoutedQ`.
* `Cslib.Crypto.Protocols.UC.hComPairSwapSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.swapPartyEnvMachine_isPPT`,
  `Cslib.Crypto.Protocols.UC.swapPartyEnvMachine_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.swapRelay_isPPT`,
  `Cslib.Crypto.Protocols.UC.swapRelay_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.swapCorruptAdv_isPPT`: uniform strict-PPT and reply-bound certificates
  for the swap adapters.
* `Cslib.Crypto.Protocols.UC.eval_exec_embedPair_swap_general`,
  `Cslib.Crypto.Protocols.UC.eval_exec_embedPair_swap_compSim`,
  `Cslib.Crypto.Protocols.UC.eval_exec_embedPair_swap_hComPairSim_eq`: exact `0`-error execution
  equivalences across `embedPair 1 0`.
* `Cslib.Crypto.Protocols.UC.hCom0_embedPair_dummyWitness`,
  `Cslib.Crypto.Protocols.UC.hCom0_embedPair_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.hCom0_embedPair_fHComWord_emulatesOn`: uniform strict-PPT transport
  from `fHComWord 0 cap` to `fHComWord 1 cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  symmetry in the hybrid model; adapted here to this library's static-corruption pull-based
  word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-level port swaps and uniform strict-PPT adapters -/

section SwapTransport

/-- Swap the two party indices `0 ↔ 1` on routed commitment network queries. -/
@[expose] def swapHComRoutedQ {NQ : Type} :
    RoutedNetQ 2 HComInput NQ → RoutedNetQ 2 HComInput NQ
  | .inl (i, x) => .inl (1 - i, x)
  | .inr q => .inr q

/-- Applying `swapHComRoutedQ` twice returns the original routed query. -/
theorem swapHComRoutedQ_involutive {NQ : Type} (q : RoutedNetQ 2 HComInput NQ) :
    swapHComRoutedQ (swapHComRoutedQ q) = q := by
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> rfl
  · rfl

private noncomputable def swapPartyWord (w : List Bool) : List Bool :=
  let q := hcomPartyPort.queryDecoder.decode w
  hcomPartyPort.query (1 - q.1, q.2)

private theorem computable_swapPartyWord :
    ComputableInPolyTime swapPartyWord encBits encBits := by
  have := hcomPartyPort.queryDecoder.computableInPolyTime
  have : ComputableInPolyTime (fun i : Fin 2 => (1 - i : Fin 2))
      (encFinEnum (Fin 2)) (encFinEnum (Fin 2)) := .of_finite _
  have hinner : ComputableInPolyTime
      (fun w : List Bool =>
        let q := hcomPartyPort.queryDecoder.decode w
        (1 - q.1, q.2))
      encBits hcomPartyPort.query := by
    realize_ppt
  exact hinner.encoding_comp

private theorem swapPartyWord_query (i : Fin 2) (x : HComInput) :
    swapPartyWord (hcomPartyPort.query (i, x)) = hcomPartyPort.query (1 - i, x) := by
  dsimp only [swapPartyWord]
  rw [hcomPartyPort.queryDecoder.decode_enc]

private theorem swapPartyWord_decode (w : List Bool) :
    hcomPartyPort.queryDecoder.decode (swapPartyWord w) =
      (1 - (hcomPartyPort.queryDecoder.decode w).1, (hcomPartyPort.queryDecoder.decode w).2) :=
  hcomPartyPort.queryDecoder.decode_enc _

private noncomputable def swapHComRoutedBits (_ : Unit) (w : List Bool) : List Bool :=
  if w.headD false then w else false :: swapPartyWord w.tail

private theorem computable_swapHComRoutedBits :
    ComputableInPolyTime (fun x : Unit × List Bool => swapHComRoutedBits x.1 x.2)
      (encProd (encFinite Unit) encBits) encBits := by
  have h1 := computable_swapPartyWord
  realize_ppt [swapHComRoutedBits]

private theorem swapHComRoutedBits_query {NQ NR : Type} (subNet : WordPort NQ NR)
    (q : RoutedNetQ 2 HComInput NQ) :
    swapHComRoutedBits () ((hcomPartyPort.sum subNet).query q) =
      (hcomPartyPort.sum subNet).query (swapHComRoutedQ q) := by
  rcases q with ⟨i, x⟩ | q
  · change (if (false :: hcomPartyPort.query (i, x)).headD false then
        false :: hcomPartyPort.query (i, x)
      else false :: swapPartyWord (false :: hcomPartyPort.query (i, x)).tail) =
      false :: hcomPartyPort.query (1 - i, x)
    simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, swapPartyWord_query]
  · change (if (true :: subNet.query q).headD false then true :: subNet.query q
        else false :: swapPartyWord (true :: subNet.query q).tail) =
      true :: subNet.query q
    simp only [List.headD_cons, ↓reduceIte]

private theorem swapHComRoutedBits_decode {NQ NR : Type} (subNet : WordPort NQ NR)
    (w : List Bool) :
    (hcomPartyPort.sum subNet).queryDecoder.decode (swapHComRoutedBits () w) =
      swapHComRoutedQ ((hcomPartyPort.sum subNet).queryDecoder.decode w) := by
  rcases w with _ | ⟨b, u⟩
  · dsimp only [swapHComRoutedBits, WordPort.sum, Decoder.sum]
    simp only [List.headD_nil, List.tail_nil, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons]
    exact congrArg Sum.inl (swapPartyWord_decode [])
  · cases b <;>
      simp only [swapHComRoutedBits, WordPort.sum, Decoder.sum, List.headD_cons, List.tail_cons,
        Bool.false_eq_true, ↓reduceIte, swapPartyWord_decode, swapHComRoutedQ]

private noncomputable def swapNetPortMap {NQ NR : Type} (netPort : WordPort NQ NR) :
    (WordInterface.net (hcomPartyPort.sum netPort)).PortMap
      (WordInterface.net (hcomPartyPort.sum netPort)) where
  queryMap := swapHComRoutedQ
  replyBack _ r := r
  channelMap _ := ()
  wordMap := swapHComRoutedBits
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request := swapHComRoutedBits_query netPort
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := computable_swapHComRoutedBits
  replyMap_poly := .snd (encFinite Unit) encBits

/-- Simulator wrapper adapting a `2`-party adversary/simulator across the `embedPair 1 0` party
swap (`pairCorrupt 1 0` on static corruptions and `swapHComRoutedQ` on routed network calls). -/
@[expose] def hComPairSwapSim {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S₀ : Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂)) :
    Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂) :=
  fun κ C =>
    let M₀ := S₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    { State := M₀.State
      init := M₀.init
      handle := fun q => StateT.mk fun s =>
        ProbOracleComp.simulate (fun qOut => ProbOracleComp.query (swapHComRoutedQ qOut))
          ((M₀.handle (swapHComRoutedQ q)).run s) }

private theorem hComPairSwapSim_adapt_eq {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (netOut : WordPort NQ₂ NR₂)
    (S₀ : Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂))
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 HComInput NQ₁)
    (s : (hComPairSwapSim S₀ κ C).State) :
    ((hComPairSwapSim S₀ κ C).handle q).run s =
      (swapNetPortMap netOut).adapt (((S₀ κ (pairCorrupt 1 0 (by decide) C)).handle
        (swapHComRoutedQ q)).run s) := rfl

private def swapPairParam (p : PPTParam 2) : PPTParam 2 :=
  { secParam := p.secParam, replyBound := p.replyBound,
    corrupted := pairCorrupt 1 0 (by decide) p.corrupted }

private theorem computable_swapPairParam :
    ComputableInPolyTime swapPairParam (encPPTParam 2) (encPPTParam 2) := by
  have hc : ComputableInPolyTime (fun C : Finset (Fin 2) =>
      pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
      (encFinite (Finset (Fin 2))) (encFinite (Finset (Fin 2))) :=
    .of_finite (encIn := encFinite (Finset (Fin 2))) (encOut := encFinite (Finset (Fin 2))) _
  realize_ppt [swapPairParam]

private noncomputable def statelessUnitCert {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {act : ℕ → Finset (Fin 2) → (q : ιE) → StateT Unit (ProbOracleComp I) (E q)}
    (h : IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun x => wordHandle (fun κ C => ⟨Unit, pure (), act κ C⟩)
        iI iE (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) :
    PPTCertificate (fun κ C => ⟨Unit, pure (), act κ C⟩) iI iE where
  codec _ _ := punitWordCodec
  init := (isPPTOn_iff_encoded.mp (by realize_ppt : ComputableInPolyTime
    (fun _ : PPTParam 2 => ([] : List Bool)) (encPPTParam 2) encBits).isPPTOn).congr fun _ => rfl
  handle := h
  normalize := by realize_ppt [punitWordCodec]
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve _ _ _ _ hr := by
    dsimp only [wordHandle] at hr
    supp_cases hr
    exact le_rfl

private theorem hComPairSwapSimCert_handle {NQ₁ NR₁ NQ₂ NR₂ : Type}
    {netOut : WordPort NQ₂ NR₂} {netIn : WordPort NQ₁ NR₁}
    {S₀ : Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂)}
    (cert₀ : PPTCertificate S₀ (WordInterface.net (hcomPartyPort.sum netOut))
      (WordInterface.net (hcomPartyPort.sum netIn))) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net (hcomPartyPort.sum netIn)).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (hComPairSwapSim S₀)
        (WordInterface.net (hcomPartyPort.sum netOut))
        (WordInterface.net (hcomPartyPort.sum netIn))
        (fun κ C => cert₀.codec κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))
        x.1 x.2.1 x.2.2) := by
  have hunit : ComputableInPolyTime (swapHComRoutedBits ()) encBits encBits := by
    have := computable_swapHComRoutedBits
    realize_ppt
  have had := CertifiedStep.adapt (chOut := (WordInterface.net (hcomPartyPort.sum netIn)).Channel)
    cert₀ (swapNetPortMap netOut) id .id' (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => List.length_take_le _ _) () (swapHComRoutedBits ()) hunit fun _ _ => le_rfl
  have hmap : ComputableInPolyTime
      (fun x : PPTParam 2 × ((WordInterface.net (hcomPartyPort.sum netIn)).Channel × List Bool) ×
          List Bool => (swapPairParam x.1, x.2.1, x.2.2))
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net (hcomPartyPort.sum netIn)).Channel) encBits)
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net (hcomPartyPort.sum netIn)).Channel) encBits) := by
    have := computable_swapPairParam
    dsimp only [encHandlerCall]
    realize_ppt
  refine (had.ppt.preprocess hmap).congr fun ⟨p, ⟨⟨⟩, w⟩, state⟩ _ _ _ => ?_
  dsimp only [wordHandle, swapPairParam, WordInterface.net]
  rw [hComPairSwapSim_adapt_eq netOut, swapHComRoutedBits_decode]
  rfl

private theorem hComPairSwapSimCert_preserve {NQ₁ NR₁ NQ₂ NR₂ : Type}
    {netOut : WordPort NQ₂ NR₂} {netIn : WordPort NQ₁ NR₁}
    {S₀ : Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂)}
    (cert₀ : PPTCertificate S₀ (WordInterface.net (hcomPartyPort.sum netOut))
      (WordInterface.net (hcomPartyPort.sum netIn)))
    (p : PPTParam 2) (req : (WordInterface.net (hcomPartyPort.sum netIn)).Channel × List Bool)
    (s : (hComPairSwapSim S₀ p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (hComPairSwapSim S₀)
      (WordInterface.net (hcomPartyPort.sum netOut))
      (WordInterface.net (hcomPartyPort.sum netIn))
      (fun κ C => cert₀.codec κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))
      p req ((cert₀.codec p.secParam
        (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) p.corrupted)).enc s))) :
    res.2.length ≤
      ((cert₀.codec p.secParam
        (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) p.corrupted)).enc s).length +
        cert₀.growth (swapPairParam p) (swapHComRoutedBits () req.2) := by
  rcases req with ⟨⟨⟩, w⟩
  have hpres := cert₀.preserve (swapPairParam p) ((), swapHComRoutedBits () w) s res
  dsimp only [wordHandle] at hres hpres
  rw [hComPairSwapSim_adapt_eq netOut] at hres
  have hdec : swapHComRoutedQ ((WordInterface.net (hcomPartyPort.sum netIn)).decodeQuery () w) =
      (WordInterface.net (hcomPartyPort.sum netIn)).decodeQuery ()
        (swapHComRoutedBits () w) :=
    (swapHComRoutedBits_decode netIn w).symm
  have hpad := (swapNetPortMap netOut).support_lowerWith_adapt (fun _ _ => rfl) p.replyBound
    (((S₀ (swapPairParam p).secParam (swapPairParam p).corrupted).handle
      ((WordInterface.net (hcomPartyPort.sum netIn)).decodeQuery ()
        (swapHComRoutedBits () w))).run
      ((cert₀.codec (swapPairParam p).secParam (swapPairParam p).corrupted).decode
        ((cert₀.codec (swapPairParam p).secParam (swapPairParam p).corrupted).enc s)))
  have hrb : p.replyBound = (swapPairParam p).replyBound := rfl
  change res ∈ OracleComp.support ((fun result =>
      (((WordInterface.net (hcomPartyPort.sum netIn)).reply
        ((WordInterface.net (hcomPartyPort.sum netIn)).decodeQuery () w)) result.1,
        (cert₀.codec (swapPairParam p).secParam (swapPairParam p).corrupted).enc result.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net (hcomPartyPort.sum netOut)) p.replyBound
        ((swapNetPortMap netOut).adapt (((S₀ (swapPairParam p).secParam
          (swapPairParam p).corrupted).handle (swapHComRoutedQ
            ((WordInterface.net (hcomPartyPort.sum netIn)).decodeQuery () w))).run
          ((cert₀.codec (swapPairParam p).secParam (swapPairParam p).corrupted).decode
            ((cert₀.codec (swapPairParam p).secParam
              (swapPairParam p).corrupted).enc s))))) at hres
  rw [hdec, OracleComp.mem_supportWith_map_iff] at hres
  refine hpres ?_
  rw [OracleComp.mem_supportWith_map_iff]
  obtain ⟨y, hy, rfl⟩ := hres
  change y ∈ OracleComp.support (ProbOracleComp.lowerWith _ p.replyBound _) at hy
  rw [hpad] at hy
  exact ⟨y, hrb ▸ hy, rfl⟩

/-- `hComPairSwapSim` preserves uniform strict-PPT adversaries and simulators. -/
theorem hComPairSwapSim_isPPT {NQ₁ NR₁ NQ₂ NR₂ : Type}
    {netOut : WordPort NQ₂ NR₂} {netIn : WordPort NQ₁ NR₁}
    {S₀ : Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂)}
    (hS₀ : S₀.IsPPT (hcomPartyPort.sum netOut) (hcomPartyPort.sum netIn)) :
    (hComPairSwapSim S₀).IsPPT (hcomPartyPort.sum netOut) (hcomPartyPort.sum netIn) := by
  obtain ⟨cert₀⟩ := hS₀
  have := computable_swapPairParam
  have := computable_swapHComRoutedBits
  exact ⟨{
    codec := fun κ C => cert₀.codec κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    init := cert₀.init.preprocess computable_swapPairParam
    handle := hComPairSwapSimCert_handle cert₀
    normalize := cert₀.normalize.comp ((computable_swapPairParam.comp (.fst _ _)).prod (.snd _ _))
    growth := fun p w => cert₀.growth (swapPairParam p) (swapHComRoutedBits () w)
    growth_poly := cert₀.growth_poly.comp
      (by realize_ppt : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool =>
        (swapPairParam pair.1, swapHComRoutedBits () pair.2))
        (encProd (encPPTParam 2) encBits) (encProd (encPPTParam 2) encBits)).polyBounded_length
    preserve := hComPairSwapSimCert_preserve cert₀ }⟩

private theorem stateT_lift_query_run {ιE : Type} {E : ιE → Type} (q : ιE) :
    (StateT.lift (m := ProbOracleComp E) (ProbOracleComp.query q)).run () =
      (fun r => (r, ())) <$> ProbOracleComp.query q := by
  rw [StateT.run_lift, bind_pure_comp]

/-- Stateless UC execution wrapper permuting party queries `0 ↔ 1` while forwarding control
queries unchanged. -/
@[expose] def swapPartyEnvMachine {Q R : Type} :
    Machine (execSpec 2 HComInput HComOutput Q R) (execSpec 2 HComInput HComOutput Q R) where
  State := Unit
  init := pure ()
  handle
    | .inl (i, x) => StateT.lift (ProbOracleComp.query
        (spec := execSpec 2 HComInput HComOutput Q R) (.inl (1 - i, x)))
    | .inr q => StateT.lift (ProbOracleComp.query
        (spec := execSpec 2 HComInput HComOutput Q R) (.inr q))

private theorem swapParty_callArg_pt {ch : Type} [Finite ch] :
    ComputableInPolyTime
      (fun call : WordCodec.Call 2 ch => (call.param, call.request.payload))
      (WordCodec.callEnc 2) (encProd (encPPTParam 2) encBits) := by
  have := WordCodec.call_param_pt (n := 2) (ch := ch)
  have := WordCodec.call_pay_pt (n := 2) (ch := ch)
  realize_ppt

private theorem swapPartyCert_handle_branch {Q R : Type} (control : WordPort Q R)
    (ch : (WordInterface.exec hcomPartyPort control).Channel)
    (wFn : List Bool → List Bool) (hw : ComputableInPolyTime wFn encBits encBits)
    (heq : ∀ (call : WordCodec.Call 2 (WordInterface.exec hcomPartyPort control).Channel)
        (State : Type)
        (oracle : (WordInterface.exec hcomPartyPort control).Channel × List Bool →
          StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle
        ((fun r => (r, ([] : List Bool))) <$>
          ((WordInterface.exec hcomPartyPort control).reply
            ((WordInterface.exec hcomPartyPort control).decodeQuery ch
              (wFn call.request.payload)) <$>
              ProbOracleComp.lowerWith (WordInterface.exec hcomPartyPort control)
                call.param.replyBound
                (ProbOracleComp.query
                  ((WordInterface.exec hcomPartyPort control).decodeQuery
                    ch (wFn call.request.payload))))) s =
      ProbOracleComp.runWith oracle
        (wordHandle (fun _ _ => swapPartyEnvMachine) (WordInterface.exec hcomPartyPort control)
          (WordInterface.exec hcomPartyPort control) (fun _ _ => punitWordCodec)
          call.param (ch, call.request.payload) call.stateWord) s) :
    IsOraclePPTOn
      (WordCodec.callEnc 2 (ch := (WordInterface.exec hcomPartyPort control).Channel))
      (encProd encBits encBits)
      (fun call =>
        wordHandle (fun _ _ => swapPartyEnvMachine) (WordInterface.exec hcomPartyPort control)
          (WordInterface.exec hcomPartyPort control) (fun _ _ => punitWordCodec)
          call.param (ch, call.request.payload) call.stateWord) := by
  let iE := WordInterface.exec hcomPartyPort control
  have hmap : ComputableInPolyTime
      (fun r : List Bool => (r, ([] : List Bool))) encBits (encProd encBits encBits) := by
    realize_ppt
  have hbase := iE.isOraclePPTOn_lowerWith_decodeQuery
    (input := encProd (encPPTParam 2) encBits)
    (ch := fun _ : PPTParam 2 × List Bool => ch)
    (word := fun x : PPTParam 2 × List Bool => wFn x.2)
    (limit := fun x : PPTParam 2 × List Bool => x.1.replyBound)
    (.const _) (hw.comp (.snd _ _)) (by realize_ppt)
  exact ((hbase.preprocess swapParty_callArg_pt).map hmap).congr heq

private theorem swapPartyCert_handle {Q R : Type} (control : WordPort Q R) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.exec hcomPartyPort control).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun _ _ => swapPartyEnvMachine)
        (WordInterface.exec hcomPartyPort control)
        (WordInterface.exec hcomPartyPort control) (fun _ _ => punitWordCodec)
        x.1 x.2.1 x.2.2) := by
  let iE := WordInterface.exec hcomPartyPort control
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun call : WordCodec.Call 2 iE.Channel => call.request.channel)
    (branch := fun ch call =>
      wordHandle (fun _ _ => swapPartyEnvMachine) iE iE (fun _ _ => punitWordCodec)
        call.param (ch, call.request.payload) call.stateWord)
    WordCodec.call_ch_pt fun ch => ?_).preprocess (WordCodec.callEnc_of_handler 2)
  rcases ch with c | c
  · refine swapPartyCert_handle_branch control (.inl c) swapPartyWord computable_swapPartyWord
      fun call State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    have hqSwap : iE.decodeQuery (.inl c) (swapPartyWord call.request.payload) =
        Sum.inl (1 - (hcomPartyPort.queryDecoder.decode call.request.payload).1,
          (hcomPartyPort.queryDecoder.decode call.request.payload).2) :=
      congrArg Sum.inl (hcomPartyPort.queryDecoder.decode_enc _)
    dsimp only [wordHandle, swapPartyEnvMachine, punitWordCodec, StateT.run, StateT.lift]
    rw [hqSwap, show iE.decodeQuery (.inl c) call.request.payload =
      Sum.inl (hcomPartyPort.queryDecoder.decode call.request.payload) from rfl]
    simp only [ProbOracleComp.lowerWith, Functor.map_map]
    rfl
  · refine swapPartyCert_handle_branch control (.inr c) _root_.id (by realize_ppt)
      fun call State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    dsimp only [wordHandle, swapPartyEnvMachine, punitWordCodec, StateT.run, StateT.lift]
    rw [show iE.decodeQuery (.inr c) call.request.payload =
      Sum.inr (control.queryDecoder.decode call.request.payload) from rfl]
    simp only [ProbOracleComp.lowerWith, Functor.map_map]
    rfl

/-- `swapPartyEnvMachine` preserves uniform strict-PPT environments across any `control` port. -/
theorem swapPartyEnvMachine_isPPT {Q R : Type} (control : WordPort Q R) :
    Machine.IsPPTFamily
      (fun (_ : ℕ) (_ : Finset (Fin 2)) => swapPartyEnvMachine (Q := Q) (R := R))
      (WordInterface.exec hcomPartyPort control)
      (WordInterface.exec hcomPartyPort control) :=
  ⟨statelessUnitCert (swapPartyCert_handle control)⟩

/-- Uniform polynomial reply bound for `swapPartyEnvMachine`. -/
theorem swapPartyEnvMachine_isReplyBounded {Q R : Type} (control : WordPort Q R) :
    Machine.IsReplyBounded
      (fun (_ : ℕ) (_ : Finset (Fin 2)) => swapPartyEnvMachine (Q := Q) (R := R))
      (WordInterface.exec hcomPartyPort control)
      (WordInterface.exec hcomPartyPort control) := by
  let iE := WordInterface.exec hcomPartyPort control
  obtain ⟨bound, hpoly, hle⟩ := iE.exists_polyBounded_reply_take (n := 2)
  refine ⟨bound, hpoly, fun p q _ ⟨r, s'⟩ hr => ?_⟩
  rcases s' with ⟨⟩
  rcases q with ⟨i, x⟩ | qNet
  · obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iE p.replyBound
      (.inl (1 - i, x)) () hr
    have hw' : r = iE.decodeReply (.inl (1 - i, x)) (List.take p.replyBound w) := hw
    have hrep : iE.reply (.inl (i, x)) r = iE.reply (.inl (1 - i, x)) r := rfl
    rw [hrep, hw']
    exact hle p (.inl (1 - i, x)) w
  · obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iE p.replyBound
      (.inr qNet) () hr
    have hw' : r = iE.decodeReply (.inr qNet) (List.take p.replyBound w) := hw
    rw [hw']
    exact hle p (.inr qNet) w

/-- Stateless adversary relay permuting routed party queries `0 ↔ 1`. -/
@[expose] def swapRelay {NQ NR : Type} :
    Adversary 2 (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun q => StateT.lift (ProbOracleComp.query (swapHComRoutedQ q)) }

private theorem swapRelayCert_handle {NQ NR : Type} (netPort : WordPort NQ NR) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net (hcomPartyPort.sum netPort)).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle swapRelay (WordInterface.net (hcomPartyPort.sum netPort))
        (WordInterface.net (hcomPartyPort.sum netPort)) (fun _ _ => punitWordCodec)
        x.1 x.2.1 x.2.2) := by
  let iN := WordInterface.net (hcomPartyPort.sum netPort)
  have hw := computable_swapHComRoutedBits
  have hmap : ComputableInPolyTime
      (fun r : List Bool => (r, ([] : List Bool))) encBits (encProd encBits encBits) := by
    realize_ppt
  have hbase := iN.isOraclePPTOn_lowerWith_decodeQuery
    (input := encProd (encPPTParam 2) encBits)
    (ch := fun _ : PPTParam 2 × List Bool => ())
    (word := fun x : PPTParam 2 × List Bool => swapHComRoutedBits () x.2)
    (limit := fun x : PPTParam 2 × List Bool => x.1.replyBound)
    (.const _) (by realize_ppt) (by realize_ppt)
  have hfin : IsOraclePPTOn (Operation := iN.Channel)
      (WordCodec.callEnc 2 (ch := iN.Channel)) (encProd encBits encBits) fun call =>
        wordHandle swapRelay iN iN (fun _ _ => punitWordCodec) call.param
          (call.request.channel, call.request.payload) call.stateWord := by
    refine ((hbase.preprocess swapParty_callArg_pt).map hmap).congr fun call State oracle s => ?_
    refine congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    have hqSwap : iN.decodeQuery () (swapHComRoutedBits () call.request.payload) =
        swapHComRoutedQ (iN.decodeQuery () call.request.payload) :=
      swapHComRoutedBits_decode netPort call.request.payload
    have hrepEq : ∀ r, iN.reply (swapHComRoutedQ (iN.decodeQuery () call.request.payload)) r =
        iN.reply (iN.decodeQuery () call.request.payload) r := fun _ => rfl
    dsimp only [wordHandle, swapRelay, punitWordCodec, StateT.run]
    rw [hqSwap]
    dsimp only [StateT.lift]
    simp only [ProbOracleComp.lowerWith, bind_pure_comp, Functor.map_map, hrepEq]
    rfl
  exact hfin.preprocess (WordCodec.callEnc_of_handler 2 (ch := iN.Channel))

/-- `swapRelay` preserves uniform strict-PPT environments. -/
theorem swapRelay_isPPT {NQ NR : Type} (netPort : WordPort NQ NR) :
    (swapRelay (NQ := NQ) (NR := NR)).IsPPT (hcomPartyPort.sum netPort)
      (hcomPartyPort.sum netPort) :=
  ⟨statelessUnitCert (swapRelayCert_handle netPort)⟩

/-- Uniform polynomial reply bound for `swapRelay`. -/
theorem swapRelay_isReplyBounded {NQ NR : Type} (netPort : WordPort NQ NR) :
    Machine.IsReplyBounded (swapRelay (NQ := NQ) (NR := NR))
      (WordInterface.net (hcomPartyPort.sum netPort))
      (WordInterface.net (hcomPartyPort.sum netPort)) := by
  let iN := WordInterface.net (hcomPartyPort.sum netPort)
  obtain ⟨bound, hpoly, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  refine ⟨bound, hpoly, fun p q _ ⟨r, s'⟩ hr => ?_⟩
  rcases s' with ⟨⟩
  obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iN p.replyBound
    (swapHComRoutedQ q) () hr
  have hw' : r = iN.decodeReply (swapHComRoutedQ q) (List.take p.replyBound w) := hw
  have hrep : iN.reply q r = iN.reply (swapHComRoutedQ q) r := rfl
  rw [hrep, hw']
  exact hle p (swapHComRoutedQ q) w

/-- Adversary wrapper permuting static corruption sets `C ↦ pairCorrupt 1 0 C`. -/
@[expose] def swapCorruptAdv {Q R NQ NR : Type}
    (A : ExecAdversary 2 HComInput HComOutput NQ NR Q R) :
    ExecAdversary 2 HComInput HComOutput NQ NR Q R :=
  fun κ C => A κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)

/-- `swapCorruptAdv` preserves uniform strict-PPT adversaries. -/
theorem swapCorruptAdv_isPPT {Q R NQ NR : Type}
    {netPort : WordPort NQ NR} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput NQ NR Q R}
    (hA : A.IsPPT (hcomPartyPort.sum netPort) control) :
    (swapCorruptAdv A).IsPPT (hcomPartyPort.sum netPort) control := by
  obtain ⟨cert⟩ := hA
  have hParam := computable_swapPairParam
  have harg : ComputableInPolyTime
      (fun x : PPTParam 2 × ((WordInterface.net control).Channel × List Bool) × List Bool =>
        (swapPairParam x.1, x.2))
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net control).Channel) encBits)
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net control).Channel) encBits) := by
    dsimp only [encHandlerCall]
    realize_ppt
  exact ⟨{
    codec := fun κ C => cert.codec κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    init := cert.init.preprocess hParam
    handle := cert.handle.preprocess harg
    normalize := cert.normalize.comp ((hParam.comp (.fst _ _)).prod (.snd _ _))
    growth := fun p w => cert.growth (swapPairParam p) w
    growth_poly := cert.growth_poly.comp
      (by realize_ppt : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
        (swapPairParam x.1, x.2)) (encProd (encPPTParam 2) encBits)
        (encProd (encPPTParam 2) encBits)).polyBounded_length
    preserve := fun p req s res hr => cert.preserve (swapPairParam p) req s res hr }⟩

/-! ### 2. Execution equivalences and UC realization transport (`embedPair 1 0`) -/

private theorem pairCorrupt_swap_mem_iff (C : Finset (Fin 2)) (i : Fin 2) :
    (1 - i ∈ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) ↔ i ∈ C := by
  fin_cases i <;> simp [pairCorrupt]

private theorem pairCorrupt_swap_involutive (C : Finset (Fin 2)) :
    pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide)
      (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) = C := by
  ext i
  fin_cases i <;> simp [pairCorrupt]

private theorem pairIndex_swap_eq (i : Fin 2) :
    pairIndex (1 : Fin 2) (0 : Fin 2) (by decide) i = some (1 - i) := by
  fin_cases i <;> rfl

private theorem corruptRouter_embedPair_swap_inl {NQ NR : Type}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR) (C : Finset (Fin 2)) (κ : ℕ)
    (i : Fin 2) (x : HComInput)
    (s : (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)).State) :
    ((corruptRouter (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
        (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))).handle
        (.inl (1 - i, x))).run s =
      ((corruptRouter C ((π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) κ C)).handle
        (.inl (i, x))).run s := by
  dsimp only [corruptRouter, Protocol.embedPair]
  rw [pairIndex_swap_eq i]
  by_cases hi : i ∈ C
  · simp [hi, (pairCorrupt_swap_mem_iff C i).mpr hi]
  · have hi' : 1 - i ∉ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C := by
      simpa [pairCorrupt_swap_mem_iff C i] using hi
    simp [hi, hi']

private theorem corruptRouter_embedPair_swap_inr {NQ NR : Type}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR) (C : Finset (Fin 2)) (κ : ℕ)
    (q : RoutedNetQ 2 HComInput NQ)
    (s : (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)).State) :
    ((corruptRouter (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
        (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))).handle
        (.inr (swapHComRoutedQ q))).run s =
      ((corruptRouter C ((π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) κ C)).handle
        (.inr q)).run s := by
  rcases q with ⟨i, x⟩ | qNet
  · dsimp only [corruptRouter, Protocol.embedPair, swapHComRoutedQ]
    by_cases hi : i ∈ C
    · simp only [routeNet, hi, (pairCorrupt_swap_mem_iff C i).mpr hi, ↓reduceIte,
        pairIndex_swap_eq i]
    · have hi' : 1 - i ∉ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C := by
        simpa [pairCorrupt_swap_mem_iff C i] using hi
      simp only [routeNet, hi, hi', ↓reduceIte]
  · dsimp only [corruptRouter, Protocol.embedPair, swapHComRoutedQ, routeNet]

private theorem swapRelay_runFrom {NQ NR α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) α) :
    (swapRelay (NQ := NQ) (NR := NR) κ C).runFrom p () =
      (fun x => (x, ())) <$> ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (swapHComRoutedQ q)) p := by
  have h := Machine.runFrom_simulate_of_forward (swapRelay (NQ := NQ) (NR := NR) κ C) ()
    (fun q => ProbOracleComp.query q) (fun q => ProbOracleComp.query (swapHComRoutedQ q))
    (fun q => by
      dsimp only [swapRelay]
      rw [Machine.runFrom_query]
      rfl) p
  rwa [ProbOracleComp.simulate_query_self] at h

private theorem execMachine_embedPair_swap_inl {Q R NQ NR : Type}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (A₁ A₂ : ExecAdversary 2 HComInput HComOutput NQ NR Q R)
    (C : Finset (Fin 2)) (κ : ℕ) (i : Fin 2) (x : HComInput)
    (fA : (A₂ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)).State → (A₁ κ C).State)
    (s : (swapPartyEnvMachine.comp (execMachine π₀ A₂ κ
      (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))).State) :
    let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
    let φ : (swapPartyEnvMachine.comp (execMachine π₀ A₂ κ C')).State →
        (execMachine (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A₁ κ C).State :=
      fun ⟨_, ⟨sA, sP⟩⟩ => (fA sA, sP)
    ((execMachine (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A₁ κ C).handle
        (.inl (i, x))).run (φ s) =
      Prod.map _root_.id φ <$>
        ((swapPartyEnvMachine.comp (execMachine π₀ A₂ κ C')).handle (.inl (i, x))).run s := by
  intro C' φ
  rcases s with ⟨⟨⟩, ⟨sA, sP⟩⟩
  dsimp only [liftAdversary, Machine.liftRight, corruptRouter] at sA sP
  have hcomp := Machine.comp_handle_of_query swapPartyEnvMachine (execMachine π₀ A₂ κ C')
    (q := .inl (i, x)) (sA := ()) (rq := .inl (1 - i, x)) (f := fun r => (r, ()))
    (stateT_lift_query_run _) (sA, sP)
  rw [hcomp]
  by_cases hi : i ∈ C
  · have hi' : 1 - i ∈ C' := (pairCorrupt_swap_mem_iff C i).mpr hi
    have hL := execMachine_handle_inl_of_mem
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A₁ κ C hi x
    have hR := execMachine_handle_inl_of_mem π₀ A₂ κ C' hi' x
    dsimp only [φ]
    rw [hL, hR]
    rfl
  · have hi' : 1 - i ∉ C' := mt (pairCorrupt_swap_mem_iff C i).mp hi
    have hL := execMachine_handle_inl_of_notMem
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A₁ κ C hi x (fA sA, sP)
    have hR := execMachine_handle_inl_of_notMem π₀ A₂ κ C' hi' x (sA, sP)
    have hπ : ((π₀ κ C').handle (.inl (1 - i, x))).run sP =
        (((π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) κ C).handle (.inl (i, x))).run
          sP := by
      have h0 := corruptRouter_embedPair_swap_inl π₀ C κ i x sP
      have hi'' : 1 - i ∉ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C := hi'
      dsimp only [corruptRouter] at h0
      simp only [hi, hi'', ↓reduceIte] at h0
      exact h0
    dsimp only [φ]
    rw [hL, hR, hπ]
    dsimp only [Prod.map, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, Protocol.embedPair, swapPartyEnvMachine]
    rw [map_bind, bind_map_left, map_eq_pure_bind]
    simp only [map_pure]
    rfl

private theorem liftRightProgram_simulate_swap {NQ NR α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) α) :
    Machine.liftRightProgram (partySpec 2 HComInput HComOutput)
      (ProbOracleComp.simulate
        (spec' := netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
        (fun q => ProbOracleComp.query (swapHComRoutedQ q)) p) =
      ProbOracleComp.simulate
        (spec' := partySpec 2 HComInput HComOutput ⊕ₒ
          netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
        (fun q => ProbOracleComp.query (.inr (swapHComRoutedQ q))) p := by
  induction p using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_sample, ih]
  | query_bind q _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_query, ih]

private theorem simulate_swapHComRoutedQ_involutive {NQ NR α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) α) :
    ProbOracleComp.simulate
      (spec' := netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
      (fun q => ProbOracleComp.query (swapHComRoutedQ q))
      (ProbOracleComp.simulate
        (spec' := netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
        (fun q => ProbOracleComp.query (swapHComRoutedQ q)) p) = p := by
  induction p using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
  | query_bind q _ ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, swapHComRoutedQ_involutive]
    exact congrArg (ProbOracleComp.query q >>= ·) (funext ih)

private theorem runFrom_corruptRouter_embedPair_swap_l {NQ NR α : Type}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR) (C : Finset (Fin 2)) (κ : ℕ)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) α)
    (sP : (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)).State) :
    (corruptRouter C ((π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 HComInput HComOutput) p) sP =
      (corruptRouter (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
          (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))).runFrom
        (Machine.liftRightProgram (partySpec 2 HComInput HComOutput)
          (ProbOracleComp.simulate (fun q => ProbOracleComp.query (swapHComRoutedQ q)) p)) sP := by
  let M₁ := corruptRouter C ((π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) κ C)
  let M₂ := corruptRouter (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))
  rw [Machine.liftRightProgram_eq_simulate, liftRightProgram_simulate_swap]
  have h := Machine.runFrom_simulate M₁ M₂ (fun s => s)
    (fun q => ProbOracleComp.query (Sum.inr q))
    (fun q => ProbOracleComp.query (Sum.inr (swapHComRoutedQ q)))
    ProbOracleComp.query
    (fun q s => by
      have h1 : M₁.runFrom (ProbOracleComp.query (Sum.inr q)) s =
          (M₁.handle (Sum.inr q)).run s := Machine.runFrom_query M₁ _ s
      have h2 : M₂.runFrom (ProbOracleComp.query (Sum.inr (swapHComRoutedQ q))) s =
          (M₂.handle (Sum.inr (swapHComRoutedQ q))).run s := Machine.runFrom_query M₂ _ s
      rw [h1, h2, ProbOracleComp.simulate_query_self]
      have hc : (M₁.handle (Sum.inr q)).run s =
          (M₂.handle (Sum.inr (swapHComRoutedQ q))).run s :=
        (corruptRouter_embedPair_swap_inr π₀ C κ q s).symm
      exact hc.trans ((id_map' _).symm.trans (congrArg (· <$> _) (funext fun ⟨_, _⟩ => rfl))))
    p sP
  rw [ProbOracleComp.simulate_query_self] at h
  exact h.trans ((congrArg (· <$> _) (funext fun ⟨_, _⟩ => rfl)).trans (id_map' _))

private theorem runFrom_corruptRouter_embedPair_swap_r {NQ NR α : Type}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR) (C : Finset (Fin 2)) (κ : ℕ)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) α)
    (sP : (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)).State) :
    (corruptRouter C ((π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 HComInput HComOutput)
          (ProbOracleComp.simulate (fun q => ProbOracleComp.query (swapHComRoutedQ q)) p)) sP =
      (corruptRouter (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
          (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))).runFrom
        (Machine.liftRightProgram (partySpec 2 HComInput HComOutput) p) sP := by
  rw [runFrom_corruptRouter_embedPair_swap_l, simulate_swapHComRoutedQ_involutive]

private theorem execMachine_comp_swapRelay_handle_inr {Q R NQ NR : Type}
    (ψ : Protocol 2 HComInput HComOutput NQ NR)
    (B : Machine (netSpec (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) (netSpec Q R))
    (C₀ : Finset (Fin 2)) (κ : ℕ) (advq : Q) (sB : B.State) (sP : (ψ κ C₀).State) :
    ((execMachine ψ (fun _ _ => B.comp (swapRelay κ C₀)) κ C₀).handle (.inr advq)).run
        ((sB, ()), sP) =
      (fun ⟨⟨r, sB'⟩, p'⟩ => (r, ((sB', ()), p'))) <$>
        (corruptRouter C₀ (ψ κ C₀)).runFrom
          (Machine.liftRightProgram (partySpec 2 HComInput HComOutput)
            (ProbOracleComp.simulate (fun q => ProbOracleComp.query (swapHComRoutedQ q))
              ((B.handle advq).run sB))) sP := by
  change (fun x : (netSpec Q R advq × (B.State × Unit)) × (ψ κ C₀).State =>
      (x.1.1, ((x.1.2.1, x.1.2.2), x.2))) <$>
    (corruptRouter C₀ (ψ κ C₀)).runFrom
      (Machine.liftRightProgram (partySpec 2 HComInput HComOutput)
        ((fun x : (netSpec Q R advq × B.State) × Unit => (x.1.1, (x.1.2, x.2))) <$>
          (swapRelay (NQ := NQ) (NR := NR) κ C₀).runFrom ((B.handle advq).run sB) ())) sP = _
  rw [swapRelay_runFrom, Functor.map_map, Machine.liftRightProgram_map]
  dsimp only [corruptRouter]
  rw [Machine.runFrom_map, Functor.map_map]
  rfl

private theorem map_pair_unit_lift {α β₁ β₂ γ δ : Type}
    (lhs : β₁ → δ) (mid : β₁ → β₂) (post : Unit × (β₂ × γ) → δ × γ)
    (hpost : ∀ b p, post ((), (mid b, p)) = (lhs b, p))
    (q : ProbOracleComp OracleSpec.empty ((α × β₁) × γ)) :
    (fun ⟨⟨r, b⟩, p⟩ => (r, (lhs b, p))) <$> q =
      Prod.map _root_.id post <$>
        (do
          let y ← (fun ⟨⟨r, b⟩, p⟩ => (r, (mid b, p))) <$> q
          pure ((y.1, ()).1, ((y.1, ()).2, y.2))) := by
  rw [map_bind, bind_map_left, map_eq_pure_bind]
  simp only [map_pure, Prod.map_apply, id_eq, hpost]

/-- Execution equivalence translating a swapped protocol `π₀.embedPair 1 0 _` with any adversary
`A` to `π₀` with `compSim swapRelay (swapCorruptAdv A)` and environment wrapper
`swapPartyEnvMachine`. -/
theorem eval_exec_embedPair_swap_general {Q R NQ NR : Type}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (A : ExecAdversary 2 HComInput HComOutput NQ NR Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput Q R) (κ : ℕ) (z : List Bool) :
    (exec (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A C Z κ z).eval =
      (exec π₀ (compSim swapRelay (swapCorruptAdv A))
        (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
        (fun κ' w' => swapPartyEnvMachine.link (Z κ' w')) κ z).eval := by
  let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
  have hRHS : (exec π₀ (compSim (swapRelay (NQ := NQ) (NR := NR)) (swapCorruptAdv A)) C'
        (fun κ' w' => swapPartyEnvMachine.link (Z κ' w')) κ z).eval =
      (exec π₀ (fun _ _ => (A κ C).comp (swapRelay κ C')) C'
        (fun κ' w' => swapPartyEnvMachine.link (Z κ' w')) κ z).eval :=
    congrArg (fun X => (exec π₀ (fun _ _ => (A κ X).comp (swapRelay κ C')) C'
      (fun κ' w' => swapPartyEnvMachine.link (Z κ' w')) κ z).eval) (pairCorrupt_swap_involutive C)
  rw [hRHS, exec, exec, ← Machine.run_comp]
  let M₂ := execMachine π₀ (fun _ _ => (A κ C).comp (swapRelay κ C')) κ C'
  let φ : (swapPartyEnvMachine.comp M₂).State →
      (execMachine (π₀.embedPair 1 0 (by decide)) A κ C).State :=
    fun ⟨(), ⟨⟨sA, ()⟩, sP⟩⟩ => (sA, sP)
  refine Machine.eval_run_map_state _ _ φ ?_ (fun q s => ?_) (Z κ z)
  · dsimp only [M₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      swapPartyEnvMachine, swapRelay, Protocol.embedPair, φ]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    rfl
  · rcases q with ⟨i, x⟩ | advq
    · exact execMachine_embedPair_swap_inl π₀ A (fun _ _ => (A κ C).comp (swapRelay κ C'))
        C κ i x (fun ⟨sA, _⟩ => sA) s
    · rcases s with ⟨⟨⟩, ⟨⟨sA, ⟨⟩⟩, sP'⟩⟩
      dsimp only [liftAdversary, Machine.liftRight, corruptRouter] at sA sP'
      have hcomp := Machine.comp_handle_of_query swapPartyEnvMachine M₂ (q := .inr advq) (sA := ())
        (rq := .inr advq) (f := fun r => (r, ()))
        (stateT_lift_query_run _) ((sA, ()), sP')
      have hM₂ : (M₂.handle (.inr advq)).run ((sA, ()), sP') =
          (fun ⟨⟨r, sA''⟩, p'⟩ => (r, ((sA'', ()), p'))) <$>
            (corruptRouter C' (π₀ κ C')).runFrom
              (Machine.liftRightProgram (partySpec 2 HComInput HComOutput)
                (ProbOracleComp.simulate (fun q => ProbOracleComp.query (swapHComRoutedQ q))
                  (((A κ C).handle advq).run sA))) sP' :=
        execMachine_comp_swapRelay_handle_inr π₀ (A κ C) C' κ advq sA sP'
      have hL : ((execMachine (π₀.embedPair 1 0 (by decide)) A κ C).handle (.inr advq)).run
            (φ ((), (sA, ()), sP')) =
          (fun ⟨⟨r, sA''⟩, p'⟩ => (r, (sA'', p'))) <$>
            (corruptRouter C ((π₀.embedPair 1 0 (by decide)) κ C)).runFrom
              (Machine.liftRightProgram _ (((A κ C).handle advq).run sA)) sP' := rfl
      have hCR := runFrom_corruptRouter_embedPair_swap_l π₀ C κ (((A κ C).handle advq).run sA) sP'
      refine hL.trans ((congrArg ((fun ⟨⟨r, sA''⟩, p'⟩ => (r, (sA'', p'))) <$> ·) hCR).trans ?_)
      refine (map_pair_unit_lift _root_.id (fun s => (s, ())) φ (fun _ _ => rfl) _).trans ?_
      exact congrArg (Prod.map _root_.id φ <$> ·)
        ((congrArg (fun p => do
            let y ← p
            pure ((y.1, ()).1, ((y.1, ()).2, y.2)))
          hM₂.symm).trans hcomp.symm)

/-- Execution equivalence translating a swapped protocol `π₀.embedPair 1 0 _` with
`compSim swapRelay (swapCorruptAdv S₀)` directly to `π₀` with `S₀`. -/
theorem eval_exec_embedPair_swap_compSim {Q R NQ NR : Type}
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (S₀ : ExecAdversary 2 HComInput HComOutput NQ NR Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput Q R) (κ : ℕ) (z : List Bool) :
    (exec (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
        (compSim swapRelay (swapCorruptAdv S₀)) C Z κ z).eval =
      (exec π₀ S₀ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
        (fun κ' w' => swapPartyEnvMachine.link (Z κ' w')) κ z).eval := by
  let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
  rw [exec, exec, ← Machine.run_comp]
  let M₂ := execMachine π₀ S₀ κ C'
  let φ : (swapPartyEnvMachine.comp M₂).State →
      (execMachine (π₀.embedPair 1 0 (by decide))
        (compSim swapRelay (swapCorruptAdv S₀)) κ C).State :=
    fun ⟨(), ⟨sS, sP⟩⟩ => ((sS, ()), sP)
  refine Machine.eval_run_map_state _ _ φ ?_ (fun q s => ?_) (Z κ z)
  · dsimp only [M₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      swapPartyEnvMachine, compSim, swapCorruptAdv, swapRelay, Protocol.embedPair, φ]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    rfl
  · rcases q with ⟨i, x⟩ | advq
    · exact execMachine_embedPair_swap_inl π₀ (compSim swapRelay (swapCorruptAdv S₀)) S₀
        C κ i x (fun sS => (sS, ())) s
    · rcases s with ⟨⟨⟩, ⟨sS, sP⟩⟩
      dsimp only [liftAdversary, Machine.liftRight, corruptRouter] at sS sP
      have hcomp := Machine.comp_handle_of_query swapPartyEnvMachine M₂ (q := .inr advq) (sA := ())
        (rq := .inr advq) (f := fun r => (r, ()))
        (stateT_lift_query_run _) (sS, sP)
      have hL : ((execMachine (π₀.embedPair 1 0 (by decide))
          (compSim swapRelay (swapCorruptAdv S₀)) κ C).handle (.inr advq)).run
            (φ ((), (sS, sP))) =
          (fun ⟨⟨r, sS'⟩, p'⟩ => (r, ((sS', ()), p'))) <$>
            (corruptRouter C ((π₀.embedPair 1 0 (by decide)) κ C)).runFrom
              (Machine.liftRightProgram (partySpec 2 HComInput HComOutput)
                (ProbOracleComp.simulate (fun q => ProbOracleComp.query (swapHComRoutedQ q))
                  (((S₀ κ C').handle advq).run sS))) sP :=
        execMachine_comp_swapRelay_handle_inr (π₀.embedPair 1 0 (by decide)) (S₀ κ C') C κ advq
          sS sP
      have hR : (M₂.handle (.inr advq)).run (sS, sP) =
          (fun ⟨⟨r, sS'⟩, p'⟩ => (r, (sS', p'))) <$> (corruptRouter C' (π₀ κ C')).runFrom
            (Machine.liftRightProgram _ (((S₀ κ C').handle advq).run sS)) sP := rfl
      have hCR := runFrom_corruptRouter_embedPair_swap_r π₀ C κ (((S₀ κ C').handle advq).run sS) sP
      refine hL.trans ((congrArg ((fun ⟨⟨r, sS'⟩, p'⟩ => (r, ((sS', ()), p'))) <$> ·) hCR).trans ?_)
      refine (map_pair_unit_lift (fun s => (s, ())) _root_.id φ (fun _ _ => rfl) _).trans ?_
      exact congrArg (Prod.map _root_.id φ <$> ·)
        ((congrArg (fun p => do
            let y ← p
            pure ((y.1, ()).1, ((y.1, ()).2, y.2)))
          hR.symm).trans hcomp.symm)

private theorem link_liftAdversary_hComPairSwapSim_swapRelay {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S₀ : Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂))
    (C : Finset (Fin 2)) (κ : ℕ)
    (p : ProbOracleComp (execSpec 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)) Bool) :
    let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
    (liftAdversary (n := 2) (In := HComInput) (Out := HComOutput)
      ((hComPairSwapSim S₀ κ C).comp (swapRelay κ C'))).link p =
      (liftAdversary (n := 2) (In := HComInput) (Out := HComOutput)
        ((swapRelay κ C').comp (S₀ κ C'))).link p := by
  intro C'
  let L₁ := liftAdversary (n := 2) (In := HComInput) (Out := HComOutput)
    ((hComPairSwapSim S₀ κ C).comp (swapRelay κ C'))
  let L₂ := liftAdversary (n := 2) (In := HComInput) (Out := HComOutput)
    ((swapRelay κ C').comp (S₀ κ C'))
  let ψ : L₂.State → L₁.State := fun ⟨(), sS⟩ => (sS, ())
  have hinit : L₁.init = ψ <$> L₂.init := by
    dsimp only [L₁, L₂, liftAdversary, Machine.liftRight, Machine.comp, swapRelay,
      hComPairSwapSim, ψ]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  have hstep : ∀ q s, (L₁.handle q).run (ψ s) = Prod.map _root_.id ψ <$> (L₂.handle q).run s := by
    rintro (⟨i, x⟩ | qNet) ⟨⟨⟩, sS⟩
    · rfl
    · let P₀ := ((S₀ κ C').handle (swapHComRoutedQ qNet)).run sS
      have hhs : (swapRelay (NQ := NQ₂) (NR := NR₂) κ C').runFrom
            (((hComPairSwapSim S₀ κ C).handle qNet).run sS) () =
          (fun x => (x, ())) <$> P₀ := by
        rw [swapRelay_runFrom]
        exact congrArg ((fun x => (x, ())) <$> ·) (simulate_swapHComRoutedQ_involutive P₀)
      have hsr : ((swapRelay (NQ := NQ₁) (NR := NR₁) κ C').handle qNet).run () =
          (fun r => (r, ())) <$> ProbOracleComp.query (swapHComRoutedQ qNet) :=
        stateT_lift_query_run _
      have hL1 : (L₁.handle (.inr qNet)).run (sS, ()) =
          (fun ⟨r, s'⟩ => (r, (s', ()))) <$>
            Machine.liftRightProgram (partySpec 2 HComInput HComOutput) P₀ := by
        have hL1₀ : (L₁.handle (.inr qNet)).run (sS, ()) =
            Machine.liftRightProgram (partySpec 2 HComInput HComOutput)
              ((fun x : (RoutedNetR HComOutput NR₁ × (S₀ κ C').State) × Unit =>
                  (x.1.1, (x.1.2, x.2))) <$>
                (swapRelay (NQ := NQ₂) (NR := NR₂) κ C').runFrom
                  (((hComPairSwapSim S₀ κ C).handle qNet).run sS) ()) := rfl
        refine hL1₀.trans ((congrArg (Machine.liftRightProgram (partySpec 2 HComInput HComOutput) ∘
          ((fun x : (RoutedNetR HComOutput NR₁ × (S₀ κ C').State) × Unit =>
              (x.1.1, (x.1.2, x.2))) <$> ·)) hhs).trans ?_)
        dsimp only [Function.comp]
        rw [Functor.map_map, Machine.liftRightProgram_map]
        rfl
      have hL2 : (L₂.handle (.inr qNet)).run ((), sS) =
          (fun ⟨r, s'⟩ => (r, ((), s'))) <$>
            Machine.liftRightProgram (partySpec 2 HComInput HComOutput) P₀ := by
        change Machine.liftRightProgram (partySpec 2 HComInput HComOutput)
          ((fun x : (_ × Unit) × (S₀ κ C').State => (x.1.1, (x.1.2, x.2))) <$>
            (S₀ κ C').runFrom
              (((swapRelay (NQ := NQ₁) (NR := NR₁) κ C').handle qNet).run ()) sS) = _
        rw [hsr, Machine.runFrom_map, Machine.runFrom_query, Functor.map_map,
          Machine.liftRightProgram_map]
        rfl
      rw [hL1, hL2, Functor.map_map]
      rfl
  have h := Machine.link_simulate L₁ L₂ ψ ProbOracleComp.query hinit (fun q s => by
    rw [ProbOracleComp.simulate_query_self]
    exact hstep q s) p
  rwa [ProbOracleComp.simulate_query_self] at h

/-- Execution equivalence for `hComPairSwapSim` under party swap `embedPair 1 0`. -/
theorem eval_exec_embedPair_swap_hComPairSim_eq {NQ₁ NR₁ NQ₂ NR₂ : Type}
    (φ₀ : Protocol 2 HComInput HComOutput NQ₂ NR₂)
    (S₀ : Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput NQ₂) (RoutedNetR HComOutput NR₂))
    (C : Finset (Fin 2))
    (D : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput NQ₁)
      (RoutedNetR HComOutput NR₁))
    (κ : ℕ) (z : List Bool) :
    (exec (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) (hComPairSwapSim S₀) C D κ z).eval =
      (exec φ₀ S₀ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
        (fun κ' w' => (liftAdversary (swapRelay κ' (pairCorrupt 1 0 (by decide) C))).link
          (swapPartyEnvMachine.link (D κ' w'))) κ z).eval := by
  let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
  rw [eval_exec_embedPair_swap_general]
  have hL :
      (exec φ₀ (compSim swapRelay (swapCorruptAdv (hComPairSwapSim S₀))) C'
        (fun κ' w' => swapPartyEnvMachine.link (D κ' w')) κ z) =
      (exec φ₀ (compSim S₀ swapRelay) C'
        (fun κ' w' => swapPartyEnvMachine.link (D κ' w')) κ z) := by
    have hLHS : (compSim swapRelay (swapCorruptAdv (hComPairSwapSim S₀)) κ C') =
        (hComPairSwapSim S₀ κ C).comp (swapRelay κ C') := by
      dsimp only [compSim, swapCorruptAdv]
      rw [pairCorrupt_swap_involutive]
    rw [exec, exec, execMachine, execMachine, Machine.run_comp, Machine.run_comp, hLHS]
    exact congrArg (corruptRouter C' (φ₀ κ C')).run
      (link_liftAdversary_hComPairSwapSim_swapRelay S₀ C κ (swapPartyEnvMachine.link (D κ z)))
  rw [hL, exec_compSim]
  rfl

/-- Intermediate step toward `#1212` (pull-based word-port UC model with uncapped `Profile.all`
real/ideal endpoints `#10521`, not ITM UC [Canetti2020]): transports a dummy-adversary realization
of `fHComWord 0 cap` with simulator `S₀` to a dummy-adversary realization of `fHComWord 1 cap` for
`π₀.embedPair 1 0 _` with simulator `hComPairSwapSim S₀`. -/
theorem hCom0_embedPair_dummyWitness {NQ NR : Type} (subNet : WordPort NQ NR)
    (cap : ℕ → ℕ) (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (S₀ : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hS₀_ppt : S₀.IsPPT (hcomPartyPort.sum hcomBackPort) (hcomPartyPort.sum subNet))
    (hClose₀ : ∀ C (D : Environment 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)),
      D.IsPPT hcomPartyPort (hcomPartyPort.sum subNet) →
      Computational.Close (exec π₀ (dummyAdversary 2 _ _) C D)
        (exec (fHComWord 0 cap).toProtocol S₀ C D)) :
    (hComPairSwapSim S₀).IsPPT (hcomPartyPort.sum hcomBackPort) (hcomPartyPort.sum subNet) ∧
      ∀ C (D : Environment 2 HComInput HComOutput
          (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)),
        D.IsPPT hcomPartyPort (hcomPartyPort.sum subNet) →
        Computational.Close
          (exec (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) (dummyAdversary 2 _ _) C D)
          (exec (fHComWord 1 cap).toProtocol (hComPairSwapSim S₀) C D) := by
  refine ⟨hComPairSwapSim_isPPT hS₀_ppt, fun C D hD => ?_⟩
  let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
  let D₁ : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) :=
    fun κ' w' => swapPartyEnvMachine.link (D κ' w')
  let D₂ : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR) :=
    fun κ' w' => (liftAdversary (swapRelay κ' C')).link (D₁ κ' w')
  have hD₁ : D₁.IsPPT hcomPartyPort (hcomPartyPort.sum subNet) :=
    hD.link (swapPartyEnvMachine_isPPT (hcomPartyPort.sum subNet))
      (swapPartyEnvMachine_isReplyBounded (hcomPartyPort.sum subNet)) C
  have hD₂ : D₂.IsPPT hcomPartyPort (hcomPartyPort.sum subNet) :=
    hD₁.link (swapRelay_isPPT subNet).liftAdversary
      ((swapRelay_isReplyBounded subNet).liftRight (iL := WordInterface.net hcomPartyPort)) C'
  have hL : Computational.Close
      (exec (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) (dummyAdversary 2 _ _) C D)
      (exec π₀ (dummyAdversary 2 _ _) C' D₂) :=
    Computational.Close.of_eval_eq fun κ z => by
      rw [eval_exec_embedPair_swap_general, exec_compSim]
      change (exec π₀ swapRelay C' (absorbAdversary C' (dummyAdversary 2 _ _) D₁) κ z).eval = _
      rw [absorbAdversary_dummy, exec_eq_exec_dummy]
      rfl
  have hR : Computational.Close
      (exec (fHComWord 0 cap).toProtocol S₀ C' D₂)
      (exec (fHComWord 1 cap).toProtocol (hComPairSwapSim S₀) C D) :=
    Computational.Close.of_eval_eq fun κ z => by
      rw [← fHComWord_toProtocol_embedPair_swap cap]
      exact (eval_exec_embedPair_swap_hComPairSim_eq (fHComWord 0 cap).toProtocol S₀ C D κ z).symm
  exact Game.Indistinguishable.trans hL
    (Game.Indistinguishable.trans (hClose₀ C' D₂ hD₂) hR)

/-- Strict-PPT party-swap transport (`embedPair 1 0`) over any `control : WordPort Q R`:
if `π₀` computationally emulates `φ₀` on `Profile.all (hcomPartyPort.sum subNet) →
Profile.all (hcomPartyPort.sum backPort)`, then `π₀.embedPair 1 0 _` emulates
`φ₀.embedPair 1 0 _` with simulator `compSim swapRelay (swapCorruptAdv S₀)` (pull-based
word-port model with uncapped `Profile.all` endpoints `#10521`, not ITM UC [Canetti2020]). -/
theorem hCom0_embedPair_emulatesOn {Q R NQ NR NQ₀ NR₀ : Type}
    (subNet : WordPort NQ NR) (backPort : WordPort NQ₀ NR₀) (control : WordPort Q R)
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (φ₀ : Protocol 2 HComInput HComOutput NQ₀ NR₀)
    (hEm : Computational.EmulatesOn hcomPartyPort control
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum backPort)) π₀ φ₀) :
    Computational.EmulatesOn hcomPartyPort control
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum backPort))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) := by
  intro A hA
  let A' := compSim (swapRelay (NQ := NQ) (NR := NR)) (swapCorruptAdv A)
  have hA' : A'.IsPPT (hcomPartyPort.sum subNet) control :=
    Machine.IsPPTFamily.comp_of_replyBounded_subsingleton (swapCorruptAdv_isPPT hA.1)
      (swapRelay_isPPT subNet) (swapRelay_isReplyBounded subNet) fun _ _ => ⟨fun _ _ => rfl⟩
  obtain ⟨S₀, hS₀_elig, _, hS₀_close⟩ := hEm A' ⟨hA', trivial⟩
  refine ⟨compSim (swapRelay (NQ := NQ₀) (NR := NR₀)) (swapCorruptAdv S₀), ?_,
    fun _ _ hZ => hZ, fun C Z hZ => ?_⟩
  · exact ⟨Machine.IsPPTFamily.comp_of_replyBounded_subsingleton
      (swapCorruptAdv_isPPT hS₀_elig.1) (swapRelay_isPPT backPort)
      (swapRelay_isReplyBounded backPort) fun _ _ => ⟨fun _ _ => rfl⟩, trivial⟩
  · let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
    let Z' : Environment 2 HComInput HComOutput Q R :=
      fun κ' w' => swapPartyEnvMachine.link (Z κ' w')
    have hZ' : Z'.IsPPT hcomPartyPort control :=
      hZ.1.link (swapPartyEnvMachine_isPPT control) (swapPartyEnvMachine_isReplyBounded control) C
    have hL : Computational.Close
        (exec (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A C Z)
        (exec π₀ A' C' Z') :=
      Computational.Close.of_eval_eq fun κ z => eval_exec_embedPair_swap_general π₀ A C Z κ z
    have hR : Computational.Close
        (exec φ₀ S₀ C' Z')
        (exec (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
          (compSim swapRelay (swapCorruptAdv S₀)) C Z) :=
      Computational.Close.of_eval_eq fun κ z =>
        (eval_exec_embedPair_swap_compSim φ₀ S₀ C Z κ z).symm
    exact Game.Indistinguishable.trans hL
      (Game.Indistinguishable.trans (hS₀_close C' Z' ⟨hZ', trivial⟩) hR)

/-- Specialized party-swap realization for `fHComWord`: any strict-PPT realization of
`fHComWord 0 cap` yields a strict-PPT realization of `fHComWord 1 cap` via `embedPair 1 0`. -/
theorem hCom0_embedPair_fHComWord_emulatesOn {Q R NQ NR : Type}
    (subNet : WordPort NQ NR) (control : WordPort Q R) (cap : ℕ → ℕ)
    (π₀ : Protocol 2 HComInput HComOutput NQ NR)
    (hEm : Computational.EmulatesOn hcomPartyPort control
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      π₀ (fHComWord 0 cap).toProtocol) :
    Computational.EmulatesOn hcomPartyPort control
      (Computational.Profile.all (hcomPartyPort.sum subNet))
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) (fHComWord 1 cap).toProtocol := by
  rw [← fHComWord_toProtocol_embedPair_swap cap]
  exact hCom0_embedPair_emulatesOn subNet hcomBackPort control π₀ (fHComWord 0 cap).toProtocol hEm

end SwapTransport

end Cslib.Crypto.Protocols.UC

end
