/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.RealizePPT

/-!
# Generic Uniform Strict-PPT Party-Swap Transport (`embedPair 1 0`)

Constructs and certifies uniform strict-PPT two-party swap transport across `Protocol.embedPair 1 0`
over any party port `WordPort.party inPort` (`inPort : WordPort In Out`), reusing the pairwise
routing helpers of `PairEmbed` and `PPT.StepBounds` (#1212).

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model (`Computational`, `PPT`, `PPT.Composition`), with zero computational hardness
assumptions (no equivalence with interactive Turing machine UC [Canetti2020] is claimed):

* `pairSwapSim` and `pairSwapAdv` permute static corruption sets via `pairCorrupt 1 0 _` and
  translate routed network calls via `embedRoutedNetQ 1 0 _`; `pairSwapAdv` preserves both
  `Adversary.IsPPT` (`pairSwapAdv_isPPT`) and `SteadyAdversaryAdmissible`
  (`steadyAdversaryAdmissible_pairSwapAdv`, scaling the per-activation request-cost budget by `3`
  via `length_partyQuery_two_le`).
* Internal execution equivalences establish exact `0`-error identity of evaluated output
  distributions across `embedPair 1 0` without hardness assumptions.
* `embedPair_swap_dummyWitness` returns a `Computational.Witness` over `Profile.all` for
  `dummyAdversary` paired with `pairSwapSim S₀`, starting from any dummy-adversary witness with
  unconstrained testers (`tester := fun _ _ _ => True`) and uncapped `Profile.all` target (#10521).
* `embedPair_swap_emulatesOn` lifts `Computational.EmulatesOn` for any pair of `pairSwapAdv`-closed
  adversary predicates with unconstrained testers over any total polynomial-time
  `control : WordPort Q R`, with direct corollaries `embedPair_swap_emulatesOn_all` (`Profile.all`)
  and `embedPair_swap_emulatesOn_steady` (`SteadyAdversaryAdmissible`, #5293, #10521).

## Main definitions

* `Cslib.Crypto.Protocols.UC.pairSwapSim`: simulator adapter across `embedPair 1 0`.
* `Cslib.Crypto.Protocols.UC.pairSwapAdv`: adversary adapter across `embedPair 1 0`.

## Main results

* `Cslib.Crypto.Protocols.UC.pairSwapSim_isPPT`: `pairSwapSim` preserves uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.pairSwapAdv_isPPT`: `pairSwapAdv` preserves uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_pairSwapAdv`: `pairSwapAdv` preserves
  `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.embedPair_swap_dummyWitness`: dummy-adversary `Computational.Witness`
  transport across `embedPair 1 0`.
* `Cslib.Crypto.Protocols.UC.embedPair_swap_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.embedPair_swap_emulatesOn_all`,
  `Cslib.Crypto.Protocols.UC.embedPair_swap_emulatesOn_steady`: profile-closed, `Profile.all`, and
  `SteadyAdversaryAdmissible` `Computational.EmulatesOn` transport across `embedPair 1 0`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization and
  symmetry in the hybrid model; adapted here to this library's static-corruption pull-based
  word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Party-swap simulator and adversary adapters -/

/-- Simulator adapter transporting a two-party simulator across the `embedPair 1 0` party swap
(`pairCorrupt 1 0 _` on static corruptions and `embedRoutedNetQ 1 0 _` on incoming and outgoing
routed network queries). -/
@[expose] def pairSwapSim {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S₀ : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) :
    Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂) :=
  fun κ C =>
    let M₀ := S₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    { State := M₀.State
      init := M₀.init
      handle := fun q => StateT.mk fun s =>
        ProbOracleComp.simulate
          (fun qOut => ProbOracleComp.query
            (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
          ((M₀.handle (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q)).run s) }

/-- Adversary adapter transporting a two-party adversary across the `embedPair 1 0` party swap
(`pairCorrupt 1 0 _` on static corruptions and `embedRoutedNetQ 1 0 _` on outgoing routed network
queries, keeping control queries unchanged). -/
@[expose] def pairSwapAdv {In Out Q R NQ NR : Type}
    (A : ExecAdversary 2 In Out NQ NR Q R) : ExecAdversary 2 In Out NQ NR Q R :=
  fun κ C =>
    let M₀ := A κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    { State := M₀.State
      init := M₀.init
      handle := fun q => StateT.mk fun s =>
        ProbOracleComp.simulate
          (fun qOut => ProbOracleComp.query
            (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
          ((M₀.handle q).run s) }

/-! ### 2. Index identities and word-level port maps -/

private theorem pairEmb_swap_eq (i : Fin 2) :
    pairEmb (1 : Fin 2) (0 : Fin 2) (by decide) i = 1 - i := by
  fin_cases i <;> rfl

private theorem pairIndex_swap_eq (i : Fin 2) :
    pairIndex (1 : Fin 2) (0 : Fin 2) (by decide) i = some (1 - i) := by
  fin_cases i <;> rfl

private theorem mem_pairCorrupt_swap (C : Finset (Fin 2)) (i : Fin 2) :
    1 - i ∈ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C ↔ i ∈ C := by
  rw [mem_pairCorrupt, pairEmb_swap_eq]
  fin_cases i <;> rfl

private theorem pairCorrupt_swap_involutive (C : Finset (Fin 2)) :
    pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide)
      (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) = C := by
  ext i
  rw [mem_pairCorrupt, pairEmb_swap_eq, mem_pairCorrupt_swap]

private theorem embedRoutedNetQ_swap_involutive {In NQ : Type} (q : RoutedNetQ 2 In NQ) :
    embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide)
      (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q) = q := by
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> rfl
  · rfl

private def swapRoutedBits {In Out : Type} (inPort : WordPort In Out)
    (_ : Unit) (w : List Bool) : List Bool :=
  if w.headD false then w
  else false :: remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide) w.tail

private theorem computable_swapRoutedBits {In Out : Type} (inPort : WordPort In Out) :
    ComputableInPolyTime (fun x : Unit × List Bool => swapRoutedBits inPort x.1 x.2)
      (encProd (encFinite Unit) encBits) encBits := by
  have := computable_remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide)
  realize_ppt [swapRoutedBits]

private theorem swapRoutedBits_query {In Out NQ NR : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (q : RoutedNetQ 2 In NQ) :
    swapRoutedBits inPort () (((WordPort.party inPort).sum subNet).query q) =
      ((WordPort.party inPort).sum subNet).query
        (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q) := by
  rcases q with ⟨i, x⟩ | q
  · change false :: remapPartyWord inPort 1 0 (by decide) ((WordPort.party inPort).query (i, x)) =
      false :: (WordPort.party inPort).query (pairEmb 1 0 (by decide) i, x)
    dsimp only [remapPartyWord]
    rw [(WordPort.party inPort).queryDecoder.decode_enc, pairIndex_swap_eq, pairEmb_swap_eq]
  · rfl

private theorem swapRoutedBits_decode {In Out NQ NR : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (w : List Bool) :
    ((WordPort.party inPort).sum subNet).queryDecoder.decode (swapRoutedBits inPort () w) =
      embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide)
        (((WordPort.party inPort).sum subNet).queryDecoder.decode w) := by
  have hrem (u : List Bool) :
      (WordPort.party (n := 2) inPort).queryDecoder.decode
          (remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide) u) =
        (pairEmb (1 : Fin 2) (0 : Fin 2) (by decide)
            ((WordPort.party (n := 2) inPort).queryDecoder.decode u).1,
          ((WordPort.party (n := 2) inPort).queryDecoder.decode u).2) := by
    rw [decode_remap_party inPort (pairIndex_swap_eq _), pairEmb_swap_eq]
  rcases w with _ | ⟨b, u⟩
  · simpa only [swapRoutedBits, WordPort.sum, Decoder.sum, List.headD_nil, List.tail_nil,
      Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, embedRoutedNetQ] using
      congrArg Sum.inl (hrem [])
  · cases b <;>
      simp only [swapRoutedBits, WordPort.sum, Decoder.sum, List.headD_cons, List.tail_cons,
        Bool.false_eq_true, ↓reduceIte, embedRoutedNetQ, hrem]

private def swapNetPortMap {In Out NQ NR : Type}
    (inPort : WordPort In Out) (netPort : WordPort NQ NR) :
    (WordInterface.net ((WordPort.party (n := 2) inPort).sum netPort)).PortMap
      (WordInterface.net ((WordPort.party (n := 2) inPort).sum netPort)) where
  queryMap := embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide)
  replyBack _ r := r
  channelMap _ := ()
  wordMap := swapRoutedBits inPort
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request := swapRoutedBits_query inPort netPort
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := computable_swapRoutedBits inPort
  replyMap_poly := .snd (encFinite Unit) encBits

/-! ### 3. Uniform strict-PPT and steady-admissibility certificates -/

private def pairSwapMachine {In Out AdvQ AdvR NQ NR : Type} (qMap : AdvQ → AdvQ)
    (M : ExecAdversary 2 In Out NQ NR AdvQ AdvR) : ExecAdversary 2 In Out NQ NR AdvQ AdvR :=
  fun κ C =>
    let M₀ := M κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
    { State := M₀.State
      init := M₀.init
      handle := fun q => StateT.mk fun s =>
        ProbOracleComp.simulate
          (fun qOut => ProbOracleComp.query
            (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
          ((M₀.handle (qMap q)).run s) }

private theorem pairSwapMachineCert_handle {In Out AdvQ AdvR NQ NR : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ NR) (ctrl : WordPort AdvQ AdvR)
    (qMap : AdvQ → AdvQ) (wMap : List Bool → List Bool)
    (hwMap : ComputableInPolyTime wMap encBits encBits)
    (hdec : ∀ w, ctrl.queryDecoder.decode (wMap w) = qMap (ctrl.queryDecoder.decode w))
    {M : ExecAdversary 2 In Out NQ NR AdvQ AdvR}
    (cert₀ : PPTCertificate M (WordInterface.net ((WordPort.party inPort).sum netOut))
      (WordInterface.net ctrl)) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net ctrl).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (pairSwapMachine qMap M)
        (WordInterface.net ((WordPort.party inPort).sum netOut)) (WordInterface.net ctrl)
        (fun κ C => cert₀.codec κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))
        x.1 x.2.1 x.2.2) := by
  have had := CertifiedStep.adapt (chOut := (WordInterface.net ctrl).Channel)
    cert₀ (swapNetPortMap inPort netOut) id .id' (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => List.length_take_le _ _) () wMap hwMap fun _ _ => le_rfl
  have hmap : ComputableInPolyTime
      (fun x : PPTParam 2 × ((WordInterface.net ctrl).Channel × List Bool) × List Bool =>
        (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) x.1, x.2))
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net ctrl).Channel) encBits)
      (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net ctrl).Channel) encBits) := by
    have := computable_pairParam (1 : Fin 2) (0 : Fin 2) (by decide)
    dsimp only [encHandlerCall]
    realize_ppt
  refine (had.ppt.preprocess hmap).congr fun ⟨p, ⟨⟨⟩, w⟩, state⟩ _ _ _ => ?_
  dsimp only [wordHandle, pairSwapMachine, pairParam, WordInterface.net,
    WordInterface.PortMap.adapt]
  rw [hdec w]
  rfl

private theorem pairSwapMachineCert_preserve {In Out AdvQ AdvR NQ NR : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ NR) (ctrl : WordPort AdvQ AdvR)
    (qMap : AdvQ → AdvQ) (wMap : List Bool → List Bool)
    (hdec : ∀ w, ctrl.queryDecoder.decode (wMap w) = qMap (ctrl.queryDecoder.decode w))
    {M : ExecAdversary 2 In Out NQ NR AdvQ AdvR}
    (cert₀ : PPTCertificate M (WordInterface.net ((WordPort.party inPort).sum netOut))
      (WordInterface.net ctrl))
    (p : PPTParam 2) (req : (WordInterface.net ctrl).Channel × List Bool)
    (s : (pairSwapMachine qMap M p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (pairSwapMachine qMap M)
      (WordInterface.net ((WordPort.party inPort).sum netOut)) (WordInterface.net ctrl)
      (fun κ C => cert₀.codec κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)) p req
      ((cert₀.codec p.secParam (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) p.corrupted)).enc
        s))) :
    res.2.length ≤
      ((cert₀.codec p.secParam (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) p.corrupted)).enc
        s).length +
        cert₀.growth (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) (wMap req.2) := by
  rcases req with ⟨⟨⟩, w⟩
  let p' := pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p
  let prog := ((M p'.secParam p'.corrupted).handle (ctrl.queryDecoder.decode (wMap w))).run
    ((cert₀.codec p'.secParam p'.corrupted).decode
      ((cert₀.codec p'.secParam p'.corrupted).enc s))
  have hpad := (swapNetPortMap inPort netOut).support_lowerWith_adapt (fun _ _ => rfl)
    p.replyBound prog
  refine cert₀.preserve p' ((), wMap w) s res ?_
  dsimp only [wordHandle, pairSwapMachine] at hres ⊢
  rw [show (WordInterface.net ctrl).decodeQuery () w = ctrl.queryDecoder.decode w from rfl,
    show qMap (ctrl.queryDecoder.decode w) = ctrl.queryDecoder.decode (wMap w) from (hdec w).symm,
    OracleComp.mem_supportWith_map_iff] at hres
  obtain ⟨y, hy, rfl⟩ := hres
  change y ∈ OracleComp.support (ProbOracleComp.lowerWith
    (WordInterface.net ((WordPort.party inPort).sum netOut)) p.replyBound
    ((swapNetPortMap inPort netOut).adapt prog)) at hy
  rw [hpad] at hy
  exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩

private def pairSwapMachineCert {In Out AdvQ AdvR NQ NR : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ NR) (ctrl : WordPort AdvQ AdvR)
    (qMap : AdvQ → AdvQ) (wMap : List Bool → List Bool)
    (hwMap : ComputableInPolyTime wMap encBits encBits)
    (hdec : ∀ w, ctrl.queryDecoder.decode (wMap w) = qMap (ctrl.queryDecoder.decode w))
    {M : ExecAdversary 2 In Out NQ NR AdvQ AdvR}
    (cert₀ : PPTCertificate M (WordInterface.net ((WordPort.party inPort).sum netOut))
      (WordInterface.net ctrl)) :
    PPTCertificate (pairSwapMachine qMap M)
      (WordInterface.net ((WordPort.party inPort).sum netOut)) (WordInterface.net ctrl) where
  codec κ C := cert₀.codec κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
  init := cert₀.init.preprocess (computable_pairParam (1 : Fin 2) (0 : Fin 2) (by decide))
  handle := pairSwapMachineCert_handle inPort netOut ctrl qMap wMap hwMap hdec cert₀
  normalize := cert₀.normalize.comp
    (((computable_pairParam (1 : Fin 2) (0 : Fin 2) (by decide)).comp (.fst _ _)).prod (.snd _ _))
  growth p w := cert₀.growth (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) (wMap w)
  growth_poly := polyBounded_comp_prod cert₀.growth_poly
    (computable_pairParam (1 : Fin 2) (0 : Fin 2) (by decide)) hwMap
  preserve := pairSwapMachineCert_preserve inPort netOut ctrl qMap wMap hdec cert₀

/-- `pairSwapSim` preserves uniform strict-PPT simulators over any party port
`WordPort.party inPort`. -/
theorem pairSwapSim_isPPT {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (inPort : WordPort In Out) {netOut : WordPort NQ₂ NR₂} {netIn : WordPort NQ₁ NR₁}
    {S₀ : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)}
    (hS₀ : S₀.IsPPT ((WordPort.party inPort).sum netOut) ((WordPort.party inPort).sum netIn)) :
    (pairSwapSim S₀).IsPPT ((WordPort.party inPort).sum netOut)
      ((WordPort.party inPort).sum netIn) := by
  obtain ⟨cert₀⟩ := hS₀
  have hw : ComputableInPolyTime (swapRoutedBits inPort ()) encBits encBits := by
    have := computable_swapRoutedBits inPort
    realize_ppt
  exact ⟨pairSwapMachineCert inPort netOut ((WordPort.party inPort).sum netIn)
    (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide)) (swapRoutedBits inPort ()) hw
    (swapRoutedBits_decode inPort netIn) cert₀⟩

/-- `pairSwapAdv` preserves uniform strict-PPT adversaries over any party port
`WordPort.party inPort`. -/
theorem pairSwapAdv_isPPT {In Out Q R NQ NR : Type}
    (inPort : WordPort In Out) {netOut : WordPort NQ NR} {control : WordPort Q R}
    {A : ExecAdversary 2 In Out NQ NR Q R}
    (hA : A.IsPPT ((WordPort.party inPort).sum netOut) control) :
    (pairSwapAdv A).IsPPT ((WordPort.party inPort).sum netOut) control := by
  obtain ⟨cert₀⟩ := hA
  exact ⟨pairSwapMachineCert inPort netOut control _root_.id _root_.id .id' (fun _ => rfl) cert₀⟩

private theorem isCostBounded_simulate_swap {In Out NQ NR α : Type}
    (inPort : WordPort In Out) (netOut : WordPort NQ NR)
    {prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α} {B : ℕ}
    (h : OracleComp.IsCostBounded
      (WordInterface.net ((WordPort.party inPort).sum netOut)).requestCost prog B) :
    OracleComp.IsCostBounded
      (WordInterface.net ((WordPort.party inPort).sum netOut)).requestCost
      (ProbOracleComp.simulate
        (spec' := netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))
        (fun q => ProbOracleComp.query
          (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q)) prog) (3 * B) := by
  let net := (WordPort.party (n := 2) inPort).sum netOut
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine ((h.add (h.add h)).interpret fun q => ?_).mono (by omega)
  rcases q with m | (⟨i, x⟩ | nq)
  · exact (ProbOracleComp.isCostBounded_sample (fun q => (net.query q).length + 1)
      (ProbComp.unifFin m) :
        OracleComp.IsCostBounded (WordInterface.net net).requestCost
          (ProbOracleComp.sample (ProbComp.unifFin m)) 0)
  · have hlen := length_partyQuery_two_le inPort (pairEmb (1 : Fin 2) (0 : Fin 2) (by decide) i) i x
    exact (ProbOracleComp.isCostBounded_query (fun q => (net.query q).length + 1)
      (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) (.inl (i, x)))).mono (by
        change (net.query (.inl (pairEmb 1 0 (by decide) i, x))).length + 1 ≤
          ((net.query (.inl (i, x))).length + 1) +
            (((net.query (.inl (i, x))).length + 1) + ((net.query (.inl (i, x))).length + 1))
        change (false :: (WordPort.party inPort).query (pairEmb 1 0 (by decide) i, x)).length + 1 ≤
          ((false :: (WordPort.party inPort).query (i, x)).length + 1) +
            (((false :: (WordPort.party inPort).query (i, x)).length + 1) +
              ((false :: (WordPort.party inPort).query (i, x)).length + 1))
        simp only [List.length_cons]
        omega)
  · exact (ProbOracleComp.isCostBounded_query (fun q => (net.query q).length + 1)
      (.inr nq)).mono (by
        change (net.query (.inr nq)).length + 1 ≤
          ((net.query (.inr nq)).length + 1) +
            (((net.query (.inr nq)).length + 1) + ((net.query (.inr nq)).length + 1))
        omega)

/-- `pairSwapAdv` preserves `SteadyAdversaryAdmissible`, keeping the same steady additive state
growth (up to `pairParam 1 0 _`) and scaling the request-cost budget by `3` via
`length_partyQuery_two_le`. -/
theorem steadyAdversaryAdmissible_pairSwapAdv {In Out Q R NQ NR : Type}
    (inPort : WordPort In Out) {netOut : WordPort NQ NR} {control : WordPort Q R}
    {A : ExecAdversary 2 In Out NQ NR Q R}
    (hA : SteadyAdversaryAdmissible ((WordPort.party inPort).sum netOut) control A) :
    SteadyAdversaryAdmissible ((WordPort.party inPort).sum netOut) control (pairSwapAdv A) where
  steady := by
    obtain ⟨cert₀, hsteady⟩ := hA.steady
    exact ⟨pairSwapMachineCert inPort netOut control _root_.id _root_.id .id' (fun _ => rfl) cert₀,
      fun p b req => hsteady (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) b req⟩
  sends := by
    obtain ⟨budget, hbudget, hsends⟩ := hA.sends
    have hpb : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool =>
          budget (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) x.1) x.2)
        (encProd (encPPTParam 2) encBits) encUnary :=
      hbudget.comp
        (((computable_pairParam (1 : Fin 2) (0 : Fin 2) (by decide)).comp (.fst _ _)).prod
          (.snd _ _))
    exact ⟨fun p req => 3 * budget (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) req,
      by realize_ppt, fun p req s => isCostBounded_simulate_swap inPort netOut
        (hsends (pairParam (1 : Fin 2) (0 : Fin 2) (by decide) p) req s)⟩

/-! ### 4. Internal environment wrapper and reply-bound helpers -/

private def swapPartyEnvMachine {In Out Q R : Type} :
    Machine (execSpec 2 In Out Q R) (execSpec 2 In Out Q R) where
  State := PUnit
  init := pure .unit
  handle
    | .inl (i, x) => StateT.lift (ProbOracleComp.query
        (spec := execSpec 2 In Out Q R) (.inl (1 - i, x)))
    | .inr q => StateT.lift (ProbOracleComp.query
        (spec := execSpec 2 In Out Q R) (.inr q))

private theorem swapPartyCert_handle_branch {In Out Q R : Type}
    (inPort : WordPort In Out) (control : WordPort Q R)
    (ch : (WordInterface.exec (WordPort.party (n := 2) inPort) control).Channel)
    (wFn : List Bool → List Bool) (hw : ComputableInPolyTime wFn encBits encBits)
    (heq : ∀ (call : WordCodec.Call 2
          (WordInterface.exec (WordPort.party (n := 2) inPort) control).Channel)
        (State : Type)
        (oracle : (WordInterface.exec (WordPort.party (n := 2) inPort) control).Channel ×
          List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle
        ((fun r => (r, ([] : List Bool))) <$>
          ((WordInterface.exec (WordPort.party (n := 2) inPort) control).reply
            ((WordInterface.exec (WordPort.party (n := 2) inPort) control).decodeQuery ch
              (wFn call.request.payload)) <$>
              ProbOracleComp.lowerWith (WordInterface.exec (WordPort.party (n := 2) inPort) control)
                call.param.replyBound
                (ProbOracleComp.query
                  ((WordInterface.exec (WordPort.party (n := 2) inPort) control).decodeQuery
                    ch (wFn call.request.payload))))) s =
      ProbOracleComp.runWith oracle
        (wordHandle (fun _ _ => swapPartyEnvMachine (In := In) (Out := Out) (Q := Q) (R := R))
          (WordInterface.exec (WordPort.party (n := 2) inPort) control)
          (WordInterface.exec (WordPort.party (n := 2) inPort) control) (fun _ _ => punitWordCodec)
          call.param (ch, call.request.payload) call.stateWord) s) :
    IsOraclePPTOn
      (WordCodec.callEnc 2
        (ch := (WordInterface.exec (WordPort.party (n := 2) inPort) control).Channel))
      (encProd encBits encBits)
      (fun call =>
        wordHandle (fun _ _ => swapPartyEnvMachine (In := In) (Out := Out) (Q := Q) (R := R))
          (WordInterface.exec (WordPort.party (n := 2) inPort) control)
          (WordInterface.exec (WordPort.party (n := 2) inPort) control) (fun _ _ => punitWordCodec)
          call.param (ch, call.request.payload) call.stateWord) := by
  let iE := WordInterface.exec (WordPort.party (n := 2) inPort) control
  have harg : ComputableInPolyTime
      (fun call : WordCodec.Call 2 iE.Channel => (call.param, call.request.payload))
      (WordCodec.callEnc 2) (encProd (encPPTParam 2) encBits) := by
    have := WordCodec.call_param_pt (n := 2) (ch := iE.Channel)
    have := WordCodec.call_pay_pt (n := 2) (ch := iE.Channel)
    realize_ppt
  have hbase := iE.isOraclePPTOn_lowerWith_decodeQuery
    (input := encProd (encPPTParam 2) encBits)
    (ch := fun _ : PPTParam 2 × List Bool => ch)
    (word := fun x : PPTParam 2 × List Bool => wFn x.2)
    (limit := fun x : PPTParam 2 × List Bool => x.1.replyBound)
    (.const _) (hw.comp (.snd _ _)) (by realize_ppt)
  exact ((hbase.preprocess harg).map (by realize_ppt : ComputableInPolyTime
    (fun r : List Bool => (r, ([] : List Bool))) encBits (encProd encBits encBits))).congr heq

private theorem swapPartyEnvMachine_isPPT {In Out Q R : Type}
    (inPort : WordPort In Out) (control : WordPort Q R) :
    Machine.IsPPTFamily
      (fun (_ : ℕ) (_ : Finset (Fin 2)) =>
        swapPartyEnvMachine (In := In) (Out := Out) (Q := Q) (R := R))
      (WordInterface.exec (WordPort.party inPort) control)
      (WordInterface.exec (WordPort.party inPort) control) := by
  let iE := WordInterface.exec (WordPort.party (n := 2) inPort) control
  refine ⟨PPTCertificate.stateless ((IsOraclePPTOn.finite_cases
    (tagEncoding := encFinite iE.Channel)
    (tag := fun call : WordCodec.Call 2 iE.Channel => call.request.channel)
    (branch := fun ch call =>
      wordHandle (fun _ _ => swapPartyEnvMachine (In := In) (Out := Out) (Q := Q) (R := R))
        iE iE (fun _ _ => punitWordCodec) call.param (ch, call.request.payload) call.stateWord)
    WordCodec.call_ch_pt fun ch => ?_).preprocess (WordCodec.callEnc_of_handler 2))⟩
  rcases ch with c | c
  · refine swapPartyCert_handle_branch inPort control (.inl c)
      (remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide))
      (computable_remapPartyWord inPort (1 : Fin 2) (0 : Fin 2) (by decide))
      fun call State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    have hq := decode_remap_party inPort (p0 := (1 : Fin 2)) (p1 := (0 : Fin 2))
      (w := call.request.payload) (pairIndex_swap_eq _)
    dsimp only [wordHandle, swapPartyEnvMachine, punitWordCodec, StateT.run, StateT.lift]
    change _ = _ <$> ProbOracleComp.lowerWith iE call.param.replyBound
      (ProbOracleComp.query (Sum.inl (1 - ((WordPort.party (n := 2) inPort).queryDecoder.decode
          call.request.payload).1,
        ((WordPort.party (n := 2) inPort).queryDecoder.decode call.request.payload).2)) >>=
        fun r => pure (r, PUnit.unit))
    rw [show iE.decodeQuery (.inl c)
      (remapPartyWord inPort 1 0 (by decide) call.request.payload) = Sum.inl _ from
        congrArg Sum.inl hq]
    simp only [ProbOracleComp.lowerWith, Functor.map_map, bind_pure_comp]
    rfl
  · refine swapPartyCert_handle_branch inPort control (.inr c) _root_.id .id'
      fun call State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    dsimp only [wordHandle, swapPartyEnvMachine, punitWordCodec, StateT.run, StateT.lift]
    rw [show iE.decodeQuery (.inr c) call.request.payload =
      Sum.inr (control.queryDecoder.decode call.request.payload) from rfl]
    simp only [ProbOracleComp.lowerWith, Functor.map_map]
    rfl

private theorem swapPartyEnvMachine_isReplyBounded {In Out Q R : Type}
    (inPort : WordPort In Out) (control : WordPort Q R) :
    Machine.IsReplyBounded
      (fun (_ : ℕ) (_ : Finset (Fin 2)) =>
        swapPartyEnvMachine (In := In) (Out := Out) (Q := Q) (R := R))
      (WordInterface.exec (WordPort.party inPort) control)
      (WordInterface.exec (WordPort.party inPort) control) := by
  let iE := WordInterface.exec (WordPort.party (n := 2) inPort) control
  obtain ⟨bound, hpoly, hle⟩ := iE.exists_polyBounded_reply_take (n := 2)
  refine ⟨bound, hpoly, fun p q _ ⟨r, s'⟩ hr => ?_⟩
  rcases s' with ⟨⟩
  rcases q with ⟨i, x⟩ | qNet
  · obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iE p.replyBound
      (.inl (1 - i, x)) PUnit.unit hr
    have hw' : r = iE.decodeReply (.inl (1 - i, x)) (List.take p.replyBound w) := hw
    have hrep : iE.reply (.inl (i, x)) r = iE.reply (.inl (1 - i, x)) r := rfl
    rw [hrep, hw']
    exact hle p (.inl (1 - i, x)) w
  · obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iE p.replyBound
      (.inr qNet) PUnit.unit hr
    have hw' : r = iE.decodeReply (.inr qNet) (List.take p.replyBound w) := hw
    rw [hw']
    exact hle p (.inr qNet) w

private theorem pairSwapAdv_dummy_isReplyBounded {In Out NQ NR : Type}
    (inPort : WordPort In Out) (netPort : WordPort NQ NR) :
    Machine.IsReplyBounded
      (pairSwapAdv (dummyAdversary 2 (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)))
      (WordInterface.net ((WordPort.party inPort).sum netPort))
      (WordInterface.net ((WordPort.party inPort).sum netPort)) := by
  let iN := WordInterface.net ((WordPort.party (n := 2) inPort).sum netPort)
  obtain ⟨bound, hpoly, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  refine ⟨bound, hpoly, fun p q _ ⟨r, s'⟩ hr => ?_⟩
  rcases s' with ⟨⟩
  dsimp only [pairSwapAdv, dummyAdversary, Machine.id, StateT.run, StateT.lift] at hr
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure] at hr
  obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iN p.replyBound
    (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q) PUnit.unit hr
  have hw' : r = iN.decodeReply (embedRoutedNetQ 1 0 (by decide) q) (List.take p.replyBound w) := hw
  have hrep : iN.reply q r = iN.reply (embedRoutedNetQ 1 0 (by decide) q) r := rfl
  rw [hrep, hw']
  exact hle p (embedRoutedNetQ 1 0 (by decide) q) w

/-! ### 5. Exact execution equivalences via `PairEmbed` -/

private theorem liftRoutedProgram_eq_simulate {n : ℕ} {In Out NQ NR α : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) :
    liftRoutedProgram p0 p1 hne prog =
      ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (embedRoutedNetQ p0 p1 hne q)) prog := by
  rw [liftRoutedProgram, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine congrArg (fun f => OracleComp.interpret f prog) (funext fun q => ?_)
  cases q with
  | inl _ => rfl
  | inr _ => rfl

private theorem simulate_embedRoutedNetQ_involutive {In Out NQ NR α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) :
    ProbOracleComp.simulate
      (fun q => ProbOracleComp.query (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q))
      (ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q))
        prog) = prog := by
  induction prog using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
  | query_bind q _ ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      embedRoutedNetQ_swap_involutive]
    exact congrArg (ProbOracleComp.query q >>= ·) (funext ih)

private theorem pairSwapAdv_involutive {In Out Q R NQ NR : Type}
    (A : ExecAdversary 2 In Out NQ NR Q R) : pairSwapAdv (pairSwapAdv A) = A := by
  funext κ C
  have h : ∀ {C₁ C₂ : Finset (Fin 2)}, C₁ = C₂ →
      Machine.mk (A κ C₁).State (A κ C₁).init (fun q => StateT.mk fun s =>
        ProbOracleComp.simulate
          (fun qOut => ProbOracleComp.query
            (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
          (ProbOracleComp.simulate
            (fun qOut => ProbOracleComp.query
              (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
            (((A κ C₁).handle q).run s))) = A κ C₂ := by
    rintro C₁ _ rfl
    cases A κ C₁ with
    | mk S init handle =>
      congr 1
      funext q
      exact StateT.ext fun s => simulate_embedRoutedNetQ_involutive ((handle q).run s)
  exact h (pairCorrupt_swap_involutive C)

private theorem runFrom_corruptRouter_embedPair_swap {In Out NQ NR α : Type}
    (π₀ : Protocol 2 In Out NQ NR) (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α)
    (sP : (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)).State) :
    (corruptRouter C ((π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 In Out) prog) sP =
      (corruptRouter (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
          (π₀ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))).runFrom
        (Machine.liftRightProgram (partySpec 2 In Out)
          (ProbOracleComp.simulate
            (fun q => ProbOracleComp.query
              (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) q)) prog)) sP := by
  have h := runFrom_corruptRouter_embedPair_liftRouted (1 : Fin 2) (0 : Fin 2) (by decide) π₀ κ C
    (liftRoutedProgram (1 : Fin 2) (0 : Fin 2) (by decide) prog) sP
  rw [liftRoutedProgram_eq_simulate, liftRoutedProgram_eq_simulate,
    simulate_embedRoutedNetQ_involutive] at h
  exact h

private theorem execMachine_embedPair_swap_inl {In Out Q R NQ NR : Type}
    (π₀ : Protocol 2 In Out NQ NR)
    (A₁ A₂ : ExecAdversary 2 In Out NQ NR Q R) (C : Finset (Fin 2)) (κ : ℕ)
    (i : Fin 2) (x : In)
    (hS : (A₂ κ (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)).State = (A₁ κ C).State)
    (s : (swapPartyEnvMachine.comp (execMachine π₀ A₂ κ
      (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C))).State) :
    let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
    let φ : (swapPartyEnvMachine.comp (execMachine π₀ A₂ κ C')).State →
        (execMachine (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A₁ κ C).State :=
      fun ⟨_, ⟨sA, sP⟩⟩ => (hS ▸ sA, sP)
    ((execMachine (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A₁ κ C).handle
        (.inl (i, x))).run (φ s) =
      Prod.map _root_.id φ <$>
        ((swapPartyEnvMachine.comp (execMachine π₀ A₂ κ C')).handle (.inl (i, x))).run s := by
  intro C' φ
  rcases s with ⟨⟨⟩, ⟨sA, sP⟩⟩
  dsimp only [liftAdversary, Machine.liftRight, corruptRouter] at sA sP
  rw [Machine.comp_handle_of_query swapPartyEnvMachine (execMachine π₀ A₂ κ C')
    (q := .inl (i, x)) (sA := .unit) (rq := .inl (1 - i, x)) (f := fun r => (r, .unit))
    (by
      dsimp only [swapPartyEnvMachine]
      rw [StateT.run_lift, bind_pure_comp]) (sA, sP)]
  by_cases hi : i ∈ C
  · have hi' : 1 - i ∈ C' := (mem_pairCorrupt_swap C i).mpr hi
    rw [execMachine_handle_inl_of_mem _ _ _ _ hi, execMachine_handle_inl_of_mem _ _ _ _ hi']
    rfl
  · have hi' : 1 - i ∉ C' := mt (mem_pairCorrupt_swap C i).mp hi
    have hcr := corruptRouter_embedPair_handle_eq (1 : Fin 2) (0 : Fin 2) (by decide) π₀ κ C
      (.inl (i, x)) sP
    dsimp only [restrictQuery, queryParty] at hcr
    rw [pairIndex_swap_eq] at hcr
    dsimp only at hcr
    have hqcr : (corruptRouter C' (π₀ κ C')).runFrom
        (ProbOracleComp.query (Sum.inl (1 - i, x))) sP =
        ((corruptRouter C' (π₀ κ C')).handle (Sum.inl (1 - i, x))).run sP :=
      Machine.runFrom_query (corruptRouter C' (π₀ κ C')) _ sP
    change ((corruptRouter C ((π₀.embedPair 1 0 (by decide)) κ C)).handle (.inl (i, x))).run sP =
      (corruptRouter C' (π₀ κ C')).runFrom (ProbOracleComp.query (.inl (1 - i, x))) sP at hcr
    rw [hqcr] at hcr
    dsimp only [corruptRouter] at hcr
    simp only [hi, hi', ↓reduceIte] at hcr
    have hL := execMachine_handle_inl_of_notMem
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A₁ κ C hi x (hS ▸ sA, sP)
    have hR := execMachine_handle_inl_of_notMem π₀ A₂ κ C' hi' x (sA, sP)
    dsimp only [φ]
    rw [hL, hR, hcr]
    dsimp only [Prod.map, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, Protocol.embedPair, swapPartyEnvMachine]
    rw [map_bind, bind_map_left, map_eq_pure_bind]
    simp only [map_pure]
    rfl

private theorem eval_exec_embedPair_swap {In Out Q R NQ NR : Type}
    (π₀ : Protocol 2 In Out NQ NR) (A : ExecAdversary 2 In Out NQ NR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 In Out Q R) (κ : ℕ) (z : List Bool) :
    (exec (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) A C Z κ z).eval =
      (exec π₀ (pairSwapAdv A) (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C)
        (fun κ' w' => swapPartyEnvMachine.link (Z κ' w')) κ z).eval := by
  let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
  let A₂ : ExecAdversary 2 In Out NQ NR Q R := fun _ _ =>
    Machine.mk (A κ C).State (A κ C).init fun q => StateT.mk fun s =>
      ProbOracleComp.simulate
        (fun qOut => ProbOracleComp.query
          (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qOut))
        (((A κ C).handle q).run s)
  have hRHS : (exec π₀ (pairSwapAdv A) C' (fun κ' w' => swapPartyEnvMachine.link (Z κ' w'))
      κ z).eval = (exec π₀ A₂ C' (fun κ' w' => swapPartyEnvMachine.link (Z κ' w')) κ z).eval :=
    congrArg (fun X => (exec π₀ (fun _ _ => Machine.mk (A κ X).State (A κ X).init fun q =>
      StateT.mk fun s => ProbOracleComp.simulate
        (fun qOut => ProbOracleComp.query (embedRoutedNetQ 1 0 (by decide) qOut))
        (((A κ X).handle q).run s)) C'
      (fun κ' w' => swapPartyEnvMachine.link (Z κ' w')) κ z).eval) (pairCorrupt_swap_involutive C)
  rw [hRHS, exec, exec, ← Machine.run_comp]
  let φ : (swapPartyEnvMachine.comp (execMachine π₀ A₂ κ C')).State →
      (execMachine (π₀.embedPair 1 0 (by decide)) A κ C).State := fun ⟨_, ⟨sA, sP⟩⟩ => (sA, sP)
  refine Machine.eval_run_map_state _ _ φ (by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      swapPartyEnvMachine, A₂, Protocol.embedPair, φ, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    rfl) (fun q s => ?_) (Z κ z)
  rcases q with ⟨i, x⟩ | advq
  · exact execMachine_embedPair_swap_inl π₀ A A₂ C κ i x rfl s
  · rcases s with ⟨⟨⟩, ⟨sA, sP⟩⟩
    dsimp only [liftAdversary, Machine.liftRight, corruptRouter] at sA sP
    rw [Machine.comp_handle_of_query swapPartyEnvMachine (execMachine π₀ A₂ κ C')
      (q := .inr advq) (sA := .unit) (rq := .inr advq) (f := fun r => (r, .unit))
      (by
        dsimp only [swapPartyEnvMachine]
        rw [StateT.run_lift, bind_pure_comp]) (sA, sP)]
    have hR := execMachine_handle_inr π₀ A₂ κ C' advq (sA, sP)
    rw [hR]
    have hCR := runFrom_corruptRouter_embedPair_swap π₀ C κ (((A κ C).handle advq).run sA) sP
    change (fun x : (_ × _) × _ => (x.1.1, (x.1.2, x.2))) <$>
      (corruptRouter C ((π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 In Out) (((A κ C).handle advq).run sA)) sP = _
    rw [hCR]
    have hq : ∀ {α β γ δ : Type} (f : γ → δ) (g : β → γ) (h : α → β)
        (r : ProbOracleComp OracleSpec.empty α),
        (fun x => f (g (h x))) <$> r = f <$> ((h <$> r) >>= fun y => pure (g y)) := by
      intro _ _ _ _ f g h r
      rw [bind_pure_comp, Functor.map_map, Functor.map_map]
    exact hq (Prod.map _root_.id φ)
      (fun y : R × (A κ C).State × (π₀ κ C').State =>
        (y.1, PUnit.unit.{1}, y.2))
      (fun x : (R × (A κ C).State) × (π₀ κ C').State => (x.1.1, (x.1.2, x.2))) _

private theorem link_liftAdversary_pairSwapSim {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S₀ : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂))
    (C : Finset (Fin 2)) (κ : ℕ)
    (p : ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)) Bool) :
    let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
    let D_s := pairSwapAdv (dummyAdversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁))
    (liftAdversary (n := 2) (In := In) (Out := Out)
      (Machine.mk (S₀ κ C').State (S₀ κ C').init fun q => StateT.mk fun s =>
        ((S₀ κ C').handle (embedRoutedNetQ 1 0 (by decide) q)).run s)).link p =
      (liftAdversary (n := 2) (In := In) (Out := Out) ((D_s κ C').comp (S₀ κ C'))).link p := by
  intro C' D_s
  let L₁ := liftAdversary (n := 2) (In := In) (Out := Out)
    (Machine.mk (S₀ κ C').State (S₀ κ C').init fun q => StateT.mk fun s =>
      ((S₀ κ C').handle (embedRoutedNetQ 1 0 (by decide) q)).run s)
  let L₂ := liftAdversary (n := 2) (In := In) (Out := Out) ((D_s κ C').comp (S₀ κ C'))
  let ψ : L₂.State → L₁.State := fun ⟨.unit, sS⟩ => sS
  have h := Machine.link_simulate L₁ L₂ ψ ProbOracleComp.query
    (by
      simp only [L₁, L₂, liftAdversary, Machine.liftRight, Machine.comp, D_s, pairSwapAdv,
        dummyAdversary, Machine.id, ψ, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure])
    (fun q s => by
      rw [ProbOracleComp.simulate_query_self]
      rcases q with ⟨i, x⟩ | qNet
      · rfl
      · rcases s with ⟨⟨⟩, sS⟩
        dsimp only [L₁, L₂, liftAdversary, Machine.liftRight, Machine.comp, D_s, pairSwapAdv,
          dummyAdversary, Machine.id, StateT.run, StateT.lift, ψ]
        change Machine.liftRightProgram (partySpec 2 In Out)
            (((S₀ κ C').handle (embedRoutedNetQ 1 0 (by decide) qNet)).run sS) =
          Prod.map _root_.id (fun ⟨_, s⟩ => s) <$>
            Machine.liftRightProgram (partySpec 2 In Out)
              ((Equiv.prodAssoc _ _ _) <$> (S₀ κ C').runFrom
                (ProbOracleComp.simulate
                  (fun qOut => ProbOracleComp.query (embedRoutedNetQ 1 0 (by decide) qOut))
                  (ProbOracleComp.query qNet >>= fun a => pure (a, PUnit.unit))) sS)
        simp only [bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
          Machine.runFrom_map, Machine.runFrom_query, Machine.liftRightProgram_map,
          Functor.map_map]
        exact (id_map' (Machine.liftRightProgram (partySpec 2 In Out)
          (((S₀ κ C').handle
            (embedRoutedNetQ (1 : Fin 2) (0 : Fin 2) (by decide) qNet)).run sS))).symm) p
  rwa [ProbOracleComp.simulate_query_self] at h

private theorem pairSwapAdv_pairSwapSim_apply {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S₀ : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂))
    (κ : ℕ) (C : Finset (Fin 2)) :
    let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
    pairSwapAdv (pairSwapSim S₀) κ C' =
      Machine.mk (S₀ κ C').State (S₀ κ C').init fun q => StateT.mk fun s =>
        ((S₀ κ C').handle (embedRoutedNetQ 1 0 (by decide) q)).run s := by
  intro C'
  have h : ∀ {C₁ C₂ : Finset (Fin 2)}, C₁ = C₂ →
      Machine.mk (S₀ κ (pairCorrupt 1 0 (by decide) C₁)).State
        (S₀ κ (pairCorrupt 1 0 (by decide) C₁)).init (fun q => StateT.mk fun s =>
          ProbOracleComp.simulate
            (fun qOut => ProbOracleComp.query (embedRoutedNetQ 1 0 (by decide) qOut))
            (ProbOracleComp.simulate
              (fun qOut => ProbOracleComp.query (embedRoutedNetQ 1 0 (by decide) qOut))
              (((S₀ κ (pairCorrupt 1 0 (by decide) C₁)).handle
                (embedRoutedNetQ 1 0 (by decide) q)).run s))) =
      Machine.mk (S₀ κ (pairCorrupt 1 0 (by decide) C₂)).State
        (S₀ κ (pairCorrupt 1 0 (by decide) C₂)).init (fun q => StateT.mk fun s =>
          ((S₀ κ (pairCorrupt 1 0 (by decide) C₂)).handle
            (embedRoutedNetQ 1 0 (by decide) q)).run s) := by
    rintro C₁ _ rfl
    congr 1
    funext q
    exact StateT.ext fun s => simulate_embedRoutedNetQ_involutive _
  exact h (pairCorrupt_swap_involutive C)

/-! ### 6. Dummy-witness and profile-closed `EmulatesOn` transport -/

/-- Generic uniform strict-PPT dummy-adversary transport across `embedPair 1 0` (pull-based
word-port UC model with unconstrained testers and uncapped `Profile.all` target `#10521`, not ITM
UC [Canetti2020]): lifts a `Computational.Witness` pairing `dummyAdversary` with `S₀` between `π₀`
and `φ₀` to a `Computational.Witness` pairing `dummyAdversary` with `pairSwapSim S₀` between
`π₀.embedPair 1 0 _` and `φ₀.embedPair 1 0 _`. -/
theorem embedPair_swap_dummyWitness {In Out NQ NR NQ₀ NR₀ : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (backPort : WordPort NQ₀ NR₀)
    {srcAdv : ExecAdversary 2 In Out NQ NR (RoutedNetQ 2 In NQ) (RoutedNetR Out NR) → Prop}
    (π₀ : Protocol 2 In Out NQ NR) (φ₀ : Protocol 2 In Out NQ₀ NR₀)
    (S₀ : ExecAdversary 2 In Out NQ₀ NR₀ (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))
    (hw : Computational.Witness (WordPort.party inPort) ((WordPort.party inPort).sum subNet)
      ⟨(WordPort.party inPort).sum subNet, srcAdv, fun _ _ _ => True⟩
      (Computational.Profile.all ((WordPort.party inPort).sum backPort))
      π₀ φ₀ (dummyAdversary 2 _ _) S₀) :
    Computational.Witness (WordPort.party inPort) ((WordPort.party inPort).sum subNet)
      (Computational.Profile.all ((WordPort.party inPort).sum subNet))
      (Computational.Profile.all ((WordPort.party inPort).sum backPort))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (dummyAdversary 2 _ _) (pairSwapSim S₀) where
  eligible := ⟨pairSwapSim_isPPT inPort hw.eligible.1, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C D hD := by
    let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
    let D_s := pairSwapAdv (dummyAdversary 2 (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))
    let D₁ : Environment 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR) :=
      fun κ' w' => swapPartyEnvMachine.link (D κ' w')
    let D₂ := absorbAdversary C' D_s D₁
    have hD₁ : D₁.IsPPT (WordPort.party inPort) ((WordPort.party inPort).sum subNet) :=
      hD.1.link (swapPartyEnvMachine_isPPT inPort _)
        (swapPartyEnvMachine_isReplyBounded inPort _) C
    have hD₂ : D₂.IsPPT (WordPort.party inPort) ((WordPort.party inPort).sum subNet) :=
      hD₁.link (pairSwapAdv_isPPT inPort (Adversary.isPPT_dummyAdversary 2 _)).liftAdversary
        ((pairSwapAdv_dummy_isReplyBounded inPort subNet).liftRight
          (iL := WordInterface.net (WordPort.party inPort))) C'
    have hL : Computational.Close
        (exec (π₀.embedPair 1 0 (by decide)) (dummyAdversary 2 _ _) C D)
        (exec π₀ (dummyAdversary 2 _ _) C' D₂) :=
      Computational.Close.of_eval_eq fun κ z => by
        rw [eval_exec_embedPair_swap, exec_eq_exec_dummy]
    have hR : Computational.Close (exec φ₀ S₀ C' D₂)
        (exec (φ₀.embedPair 1 0 (by decide)) (pairSwapSim S₀) C D) :=
      Computational.Close.of_eval_eq fun κ z => by
        symm
        rw [eval_exec_embedPair_swap, exec, execMachine, Machine.run_comp,
          pairSwapAdv_pairSwapSim_apply, link_liftAdversary_pairSwapSim S₀ C κ]
        have hc := congrArg ProbComp.eval (exec_compSim φ₀ S₀ D_s C' D₁ κ z)
        rw [exec, execMachine, Machine.run_comp] at hc
        exact hc
    exact Game.Indistinguishable.trans hL
      (Game.Indistinguishable.trans (hw.close C' D₂ ⟨hD₂, trivial⟩) hR)

/-- Generic profile-closed strict-PPT party-swap transport (`embedPair 1 0`) over any
`inPort : WordPort In Out` and `control : WordPort Q R` (pull-based word-port UC model with
unconstrained testers, not ITM UC [Canetti2020]): whenever `srcAdv` and `tgtAdv` are preserved by
`pairSwapAdv`, `Computational.EmulatesOn` lifts from `(π₀, φ₀)` to
`(π₀.embedPair 1 0 _, φ₀.embedPair 1 0 _)`. -/
theorem embedPair_swap_emulatesOn {In Out Q R NQ NR NQ₀ NR₀ : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (backPort : WordPort NQ₀ NR₀)
    (control : WordPort Q R)
    {srcAdv : ExecAdversary 2 In Out NQ NR Q R → Prop}
    {tgtAdv : ExecAdversary 2 In Out NQ₀ NR₀ Q R → Prop}
    (hsrc : ∀ A, A.IsPPT ((WordPort.party inPort).sum subNet) control →
      srcAdv A → srcAdv (pairSwapAdv A))
    (htgt : ∀ S, S.IsPPT ((WordPort.party inPort).sum backPort) control →
      tgtAdv S → tgtAdv (pairSwapAdv S))
    (π₀ : Protocol 2 In Out NQ NR) (φ₀ : Protocol 2 In Out NQ₀ NR₀)
    (hEm : Computational.EmulatesOn (WordPort.party inPort) control
      ⟨(WordPort.party inPort).sum subNet, srcAdv, fun _ _ _ => True⟩
      ⟨(WordPort.party inPort).sum backPort, tgtAdv, fun _ _ _ => True⟩ π₀ φ₀) :
    Computational.EmulatesOn (WordPort.party inPort) control
      ⟨(WordPort.party inPort).sum subNet, srcAdv, fun _ _ _ => True⟩
      ⟨(WordPort.party inPort).sum backPort, tgtAdv, fun _ _ _ => True⟩
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) := by
  intro A hA
  obtain ⟨S₀, hS₀_elig, _, hS₀_close⟩ :=
    hEm (pairSwapAdv A) ⟨pairSwapAdv_isPPT inPort hA.1, hsrc A hA.1 hA.2⟩
  refine ⟨pairSwapAdv S₀, ⟨pairSwapAdv_isPPT inPort hS₀_elig.1, htgt S₀ hS₀_elig.1 hS₀_elig.2⟩,
    fun _ _ hZ => hZ, fun C Z hZ => ?_⟩
  let C' := pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C
  let Z' : Environment 2 In Out Q R := fun κ' w' => swapPartyEnvMachine.link (Z κ' w')
  have hZ' : Z'.IsPPT (WordPort.party inPort) control :=
    hZ.1.link (swapPartyEnvMachine_isPPT inPort control)
      (swapPartyEnvMachine_isReplyBounded inPort control) C
  have hL : Computational.Close (exec (π₀.embedPair 1 0 (by decide)) A C Z)
      (exec π₀ (pairSwapAdv A) C' Z') :=
    Computational.Close.of_eval_eq fun κ z => eval_exec_embedPair_swap π₀ A C Z κ z
  have hR : Computational.Close (exec φ₀ S₀ C' Z')
      (exec (φ₀.embedPair 1 0 (by decide)) (pairSwapAdv S₀) C Z) :=
    Computational.Close.of_eval_eq fun κ z => by
      rw [eval_exec_embedPair_swap, pairSwapAdv_involutive]
  exact Game.Indistinguishable.trans hL
    (Game.Indistinguishable.trans (hS₀_close C' Z' ⟨hZ', trivial⟩) hR)

/-- `Profile.all` specialization of `embedPair_swap_emulatesOn` (uncapped endpoints, `#10521`). -/
theorem embedPair_swap_emulatesOn_all {In Out Q R NQ NR NQ₀ NR₀ : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (backPort : WordPort NQ₀ NR₀)
    (control : WordPort Q R)
    (π₀ : Protocol 2 In Out NQ NR) (φ₀ : Protocol 2 In Out NQ₀ NR₀)
    (hEm : Computational.EmulatesOn (WordPort.party inPort) control
      (Computational.Profile.all ((WordPort.party inPort).sum subNet))
      (Computational.Profile.all ((WordPort.party inPort).sum backPort)) π₀ φ₀) :
    Computational.EmulatesOn (WordPort.party inPort) control
      (Computational.Profile.all ((WordPort.party inPort).sum subNet))
      (Computational.Profile.all ((WordPort.party inPort).sum backPort))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) :=
  embedPair_swap_emulatesOn inPort subNet backPort control
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) π₀ φ₀ hEm

/-- `SteadyAdversaryAdmissible` specialization of `embedPair_swap_emulatesOn` targeting uncapped
`Profile.all` (`#5293`, `#10521`). -/
theorem embedPair_swap_emulatesOn_steady {In Out Q R NQ NR NQ₀ NR₀ : Type}
    (inPort : WordPort In Out) (subNet : WordPort NQ NR) (backPort : WordPort NQ₀ NR₀)
    (control : WordPort Q R)
    (π₀ : Protocol 2 In Out NQ NR) (φ₀ : Protocol 2 In Out NQ₀ NR₀)
    (hEm : Computational.EmulatesOn (WordPort.party inPort) control
      ⟨(WordPort.party inPort).sum subNet,
        SteadyAdversaryAdmissible ((WordPort.party inPort).sum subNet) control, fun _ _ _ => True⟩
      (Computational.Profile.all ((WordPort.party inPort).sum backPort)) π₀ φ₀) :
    Computational.EmulatesOn (WordPort.party inPort) control
      ⟨(WordPort.party inPort).sum subNet,
        SteadyAdversaryAdmissible ((WordPort.party inPort).sum subNet) control, fun _ _ _ => True⟩
      (Computational.Profile.all ((WordPort.party inPort).sum backPort))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (φ₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) :=
  embedPair_swap_emulatesOn inPort subNet backPort control
    (fun _ _ h => steadyAdversaryAdmissible_pairSwapAdv inPort h)
    (fun _ _ _ => trivial) π₀ φ₀ hEm

/-! ### 7. Polymorphic sanity witness -/

private example {In Out NQ NR : Type} (inPort : WordPort In Out) (subNet : WordPort NQ NR)
    (π₀ : Protocol 2 In Out NQ NR) :
    Computational.EmulatesOn (WordPort.party (n := 2) inPort)
      ((WordPort.party (n := 2) inPort).sum subNet)
      (Computational.Profile.all ((WordPort.party (n := 2) inPort).sum subNet))
      (Computational.Profile.all ((WordPort.party (n := 2) inPort).sum subNet))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
      (π₀.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)) ∧
    SteadyAdversaryAdmissible ((WordPort.party (n := 2) inPort).sum subNet)
      ((WordPort.party (n := 2) inPort).sum subNet)
      (pairSwapAdv (dummyAdversary 2 (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))) :=
  ⟨embedPair_swap_emulatesOn_all inPort subNet subNet
      ((WordPort.party (n := 2) inPort).sum subNet) π₀ π₀
      fun A hA => ⟨A, hA, fun _ _ h => h, fun _ _ _ => Game.Indistinguishable.refl _ _⟩,
    steadyAdversaryAdmissible_pairSwapAdv inPort (steadyAdversaryAdmissible_dummy 2 _)⟩

end Cslib.Crypto.Protocols.UC

end
