/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Crypto.Protocols.MPC.Yao
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Share-output Yao two-party protocol in the oblivious-transfer hybrid model

A non-decoding variant of Yao's two-party protocol (`CslibFrontier.Crypto.Protocols.MPC.Yao`)
where the garbler withholds the output decoding bits and keeps the per-output-wire keys and
permutation bits as its local output share, while the evaluator outputs the active point-and-permute
wire labels produced by evaluating the garbled table. This provides the non-decoding share-output
interface used by ABY's garbled-circuit conversions (`A2Y`, `A2B`) in
[DemmlerSchneiderZohner2015] (using independent per-wire keys rather than Free-XOR, and packaging
party `0`'s output as `ABY.YGarblerShare`).

Party `0` (garbler) holds `x₀ : Fin n₀ → Bool` and party `1` (evaluator) holds `x₁ : Fin n₁ → Bool`.
The garbler samples uniform wire keys and permutation bits (`sampleGarblerCoins`), sends the garbled
table and the labels of its own input wires (`YaoShareMessage`, omitting `decoding`), and runs one
batched oblivious transfer `batchOTSpec n₁ (K × Bool)` delivering the evaluator's input labels.
Party `0` outputs
`⟨fun o b => c.key (C.outputs o, b + c.perm (C.outputs o)), outputDecoding C c.perm⟩`
and party `1` outputs the evaluated active output labels `yaoShareEval F tw M Y`.

* **Correctness** (`yaoShare_output_of_mem_support`): in every run, the evaluator's active output
  label on wire `o` is `g.label o (y o)` where `g : ABY.YGarblerShare m K` is the garbler's output
  and `y = C.eval I (yaoInput x)`.
* **Privacy against the garbler** (`idealJoint_yaoShare_garbler`,
  `semiHonestAdvantage_yaoShare_garbler`): when `C.outputs` is injective, the simulator
  `yaoShareGarblerSim` samples fresh garbler coins and overrides the output wires to match the
  garbler's ideal output `g : ABY.YGarblerShare m K`, reproducing the real joint distribution
  identically (advantage `0`).

## Scope

Like `CslibFrontier.Crypto.Protocols.MPC.Yao`, this module works in the single-instance
batched-OT hybrid model (`batchOTWorld`): running time, asymptotic security parameters, PPT
simulator/reduction certification, and concrete OT instantiation are not tracked here (tracked in
#13261 and #5293). Computational PRF-reduction privacy against a corrupted evaluator (along with
the evaluator simulator and output-key-aware garbling reduction) is likewise deferred to
#13261 / #5293.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.YaoShareOut`,
  `Cslib.Crypto.Protocols.MPC.YaoShareMessage`, `Cslib.Crypto.Protocols.MPC.yaoShareSchedule`:
  types and schedule for share-output Yao.
* `Cslib.Crypto.Protocols.MPC.yaoShareFunctionality`: randomized ideal functionality sampling
  uniform `ABY.YGarblerShare m K` for `P₀` and delivering the active output labels
  `g.label o (C.eval I (yaoInput x) o)` to `P₁`.
* `Cslib.Crypto.Protocols.MPC.yaoShareProtocol`: share-output Yao protocol in `batchOTWorld`.
* `Cslib.Crypto.Protocols.MPC.yaoShareGarblerSim`: semi-honest garbler simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.yaoShare_output_of_mem_support`: output share validity.
* `Cslib.Crypto.Protocols.MPC.idealJoint_yaoShare_garbler`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_yaoShare_garbler`: perfect garbler privacy.

## References

* [A. C. Yao, *How to Generate and Exchange Secrets*][Yao1986]
* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections III–IV.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Circuits Cslib.Crypto.Garbling Probability

universe v

variable {σ : Signature.{v}} {n₀ n₁ m : ℕ} {K T : Type}

/-- The share-output types: party `0` (garbler) outputs `ABY.YGarblerShare m K`, and party `1`
(evaluator) outputs the active output wire labels `Fin m → K × Bool`. -/
@[expose, reducible] def YaoShareOut (m : ℕ) (K : Type) : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type)
    (ABY.YGarblerShare m K) (fun _ => Fin m → K × Bool) i

/-- The garbler's message in share-output Yao: the garbled table and the labels of the garbler's
input bits, with no output decoding bits. -/
@[ext] structure YaoShareMessage (n₀ : ℕ) {n₁ m s : ℕ} (τ : Circuit.Topology (n₀ + n₁) m s)
    (K : Type) where
  /-- The garbled table. -/
  table : Row τ → K × Bool
  /-- The labels of the garbler's input bits. -/
  labels : Fin n₀ → K × Bool

/-- The schedule of share-output Yao: the garbler sends `YaoShareMessage`, then the parties run
one batched oblivious transfer for the evaluator's input labels. -/
@[expose, reducible] def yaoShareSchedule (C : Circuit σ (n₀ + n₁) m) (K : Type) :
    Schedule 2 (batchOTSpec n₁ (K × Bool)) :=
  [.message 0 1 (YaoShareMessage n₀ C.topology K),
    .oracle () (Function.Embedding.refl (Fin 2))]

/-- Build the garbler's share-output message from a garbled circuit and the garbler's input. -/
@[expose] def YaoShareMessage.ofGarbled {s : ℕ} {τ : Circuit.Topology (n₀ + n₁) m s}
    (G : Garbled τ K) (x₀ : Fin n₀ → Bool) : YaoShareMessage n₀ τ K where
  table := G.table
  labels := fun i => G.encoding (Fin.castAdd n₁ i) (x₀ i)

/-- The evaluator's share output: evaluate the garbled table on the garbler's and evaluator's input
labels without decoding the output colour bits. -/
@[expose] def yaoShareEval {s : ℕ} {τ : Circuit.Topology (n₀ + n₁) m s} [AddCommGroup K]
    (F : K → T → K × Bool) (tw : Slot τ → T) (M : YaoShareMessage n₀ τ K)
    (Y : Fin n₁ → K × Bool) : Fin m → K × Bool :=
  evaluate τ F tw M.table (Fin.append M.labels Y)

/-- The local state of each party after the oblivious transfer in share-output Yao. -/
@[expose, reducible] def YaoShareFinal (C : Circuit σ (n₀ + n₁) m) (K : Type) (i : Fin 2) : Type :=
  ((YaoIn n₀ n₁ i × YaoCoins C K i) ×
      (Round.message (spec := batchOTSpec n₁ (K × Bool)) 0 1
        (YaoShareMessage n₀ C.topology K)).Received i) ×
    (Round.oracle (spec := batchOTSpec n₁ (K × Bool)) ()
      (Function.Embedding.refl (Fin 2))).Received i

/-- Package garbler output share `g : ABY.YGarblerShare m K` and circuit output `y` into the
two-party `YaoShareOut` tuple using `ABY.YGarblerShare.label`. -/
@[expose] def yaoShareOutputs (g : ABY.YGarblerShare m K) (y : Fin m → Bool) :
    (i : Fin 2) → YaoShareOut m K i :=
  fun i => Fin.cases (motive := fun i => YaoShareOut m K i)
    g (fun _ o => g.label o (y o)) i

/-- The randomized ideal functionality of share-output Yao: samples a fresh uniform
`ABY.YGarblerShare m K` for `P₀` and delivers the corresponding active output labels for
`C.eval I (yaoInput x)` to `P₁`. -/
@[expose] noncomputable def yaoShareFunctionality [Fintype K] [Nonempty K]
    (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool) :
    Functionality 2 (YaoIn n₀ n₁) (YaoShareOut m K) :=
  fun x => do
    let g ← ProbComp.uniform (ABY.YGarblerShare m K)
    return yaoShareOutputs g (C.eval I (yaoInput x))

/-- The garbler's view in share-output Yao: its input and coins; it receives nothing. -/
@[expose] def garblerShareView (C : Circuit σ (n₀ + n₁) m) (x₀ : Fin n₀ → Bool)
    (c : GarblerCoins C K) :
    PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) 0 where
  input := x₀
  coins := c
  received :=
    (fun h => absurd h (by decide),
      (fun s hs => Fin.cases (motive := fun s => s = 0 → (batchOTSpec n₁ (K × Bool)).Answer () s)
        (fun _ => ()) (fun j hj => absurd hj (Fin.succ_ne_zero j)) s hs, ()))

/-- Override a garbler coin sample on `C`'s output wires so that its output wire keys and
permutation bits match `g : ABY.YGarblerShare m K`. -/
@[expose] noncomputable def overrideOutputCoins (C : Circuit σ (n₀ + n₁) m)
    (g : ABY.YGarblerShare m K) (c : GarblerCoins C K) :
    GarblerCoins C K where
  key wc :=
    Function.extend C.outputs (fun o b => g.key o (b + g.perm o)) (fun w b => c.key (w, b))
      wc.1 wc.2
  perm := Function.extend C.outputs g.perm c.perm

/-- Simulator for a corrupted garbler in share-output Yao: samples fresh garbler coins and
overrides the output wires to match the garbler's ideal output `g : ABY.YGarblerShare m K`. -/
@[expose] noncomputable def yaoShareGarblerSim (C : Circuit σ (n₀ + n₁) m) (K : Type)
    [Fintype K] [Nonempty K] :
    CoalitionSimulator (yaoShareSchedule C K) (YaoIn n₀ n₁) (YaoCoins C K) (YaoShareOut m K) {0} :=
  fun xI yI => do
    let c ← sampleGarblerCoins C K
    return singletonView
      (garblerShareView C (xI ⟨0, Finset.mem_singleton_self 0⟩)
        (overrideOutputCoins C (yI ⟨0, Finset.mem_singleton_self 0⟩) c))

variable [AddCommGroup K]

/-- The garbler's message in share-output Yao from its input and coins. -/
@[expose] def yaoShareSend (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (st : (Fin n₀ → Bool) × GarblerCoins C K) : YaoShareMessage n₀ C.topology K :=
  let (x₀, c) := st
  .ofGarbled (garbleWith C I F tw c.key c.perm) x₀

/-- The oblivious-transfer queries in share-output Yao. -/
@[expose] def yaoShareQuery (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (s : Fin 2)
    (st : (YaoIn n₀ n₁ s × YaoCoins C K s) ×
      (Round.message (spec := batchOTSpec n₁ (K × Bool)) 0 1
        (YaoShareMessage n₀ C.topology K)).Received s) :
    (batchOTSpec n₁ (K × Bool)).Query () s :=
  Fin.cases
    (motive := fun s => (YaoIn n₀ n₁ s × YaoCoins C K s) ×
      (Round.message (spec := batchOTSpec n₁ (K × Bool)) 0 1
        (YaoShareMessage n₀ C.topology K)).Received s → (batchOTSpec n₁ (K × Bool)).Query () s)
    (fun ((_, c), _) j => (garbleWith C I F tw c.key c.perm).encoding (Fin.natAdd n₀ j))
    (fun _ ((x₁, _), _) => x₁) s st

/-- The outputs of share-output Yao: party `0` outputs its output wire keys and permutation bits
from its coins, and party `1` outputs the evaluated active output wire labels. -/
@[expose] def yaoShareOutput (C : Circuit σ (n₀ + n₁) m) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (i : Fin 2) (st : YaoShareFinal C K i) : YaoShareOut m K i :=
  Fin.cases (motive := fun i => YaoShareFinal C K i → YaoShareOut m K i)
    (fun (((_, c), _), _) =>
      ⟨fun o b => c.key (C.outputs o, b + c.perm (C.outputs o)), outputDecoding C c.perm⟩)
    (fun j ((_, msg), ot) => yaoShareEval F tw (msg (Fin.fin_one_eq_zero j ▸ rfl))
      (ot 1 (Fin.fin_one_eq_zero j ▸ rfl)))
    i st

/-- Share-output Yao protocol in the batched oblivious-transfer hybrid model: like `yaoProtocol`,
except the garbler omits output decoding bits from its message and keeps the output wire keys and
permutation bits as its local output share while the evaluator outputs the active output labels. -/
@[expose] noncomputable def yaoShareProtocol [Fintype K]
    (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) :
    Protocol 2 (batchOTSpec n₁ (K × Bool)) (yaoShareSchedule C K) (YaoIn n₀ n₁) (YaoCoins C K)
      (YaoShareOut m K) where
  sampleCoins := (yaoProtocol C I F tw).sampleCoins
  steps :=
    .message (yaoShareSend C I F tw)
      (.oracle (yaoShareQuery C I F tw) (.done (yaoShareOutput C F tw)))

private def yaoShareReceived (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (st : (i : Fin 2) → YaoIn n₀ n₁ i × YaoCoins C K i) (i : Fin 2) :
    (yaoShareSchedule C K).Received i :=
  (Round.deliverMessage (yaoShareSend C I F tw (st 0)) i,
    Round.deliverOracle (spec := batchOTSpec n₁ (K × Bool)) (op := ())
      (Function.Embedding.refl (Fin 2))
      (batchOTAnswer fun s =>
        yaoShareQuery C I F tw s
          (st s, Round.deliverMessage (yaoShareSend C I F tw (st 0)) s)) i, ())

private theorem evalWith_yaoShareSteps [Fintype K] (C : Circuit σ (n₀ + n₁) m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (st : (i : Fin 2) → YaoIn n₀ n₁ i × YaoCoins C K i) :
    (yaoShareProtocol C I F tw).steps.evalWith (batchOTWorld n₁ (K × Bool)) st =
      PMF.pure (yaoShareReceived C I F tw st) := by
  refine (Steps.evalWith_message _ _ _ _).trans
    ((congrArg (PMF.map _) (Steps.evalWith_oracle _ _ _ _)).trans ?_)
  simp only [pmf_norm, Steps.evalWith_done, batchOTWorld]
  rfl

private theorem yaoShareEval_ofGarbled (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (c : GarblerCoins C K)
    (x₀ : Fin n₀ → Bool) (x₁ : Fin n₁ → Bool) :
    yaoShareEval F tw (.ofGarbled (garbleWith C I F tw c.key c.perm) x₀)
        (fun j => (garbleWith C I F tw c.key c.perm).encoding (Fin.natAdd n₀ j) (x₁ j)) =
      fun o =>
        (c.key (C.outputs o, C.eval I (Fin.append x₀ x₁) o + c.perm (C.outputs o)),
          C.eval I (Fin.append x₀ x₁) o + outputDecoding C c.perm o) := by
  have hEnc : Fin.append (YaoShareMessage.ofGarbled (garbleWith C I F tw c.key c.perm) x₀).labels
      (fun j => (garbleWith C I F tw c.key c.perm).encoding (Fin.natAdd n₀ j) (x₁ j)) =
      encode (inputEncoding c.key c.perm) (Fin.append x₀ x₁) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp only [YaoShareMessage.ofGarbled, garbleWith, Fin.append_left, Fin.append_right, encode]
  have hEval := evaluate_eq_of_evalStep C.isOrdered_topology F tw
    (garbleTable C I F tw c.key c.perm) (encode (inputEncoding c.key c.perm) (Fin.append x₀ x₁))
    (activeLabel C I c.key c.perm (Fin.append x₀ x₁))
    (evalStep_activeLabel C I F tw c.key c.perm (Fin.append x₀ x₁))
  rw [yaoShareEval, hEnc]
  exact hEval

private theorem evalWith_yaoShare [Fintype K] (C : Circuit σ (n₀ + n₁) m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : (i : Fin 2) → YaoIn n₀ n₁ i) :
    (yaoShareProtocol C I F tw).evalWith (batchOTWorld n₁ (K × Bool)) x =
      (ProbComp.eval (sampleGarblerCoins C K)).map fun c =>
        (fun i => ⟨x i, yaoCoins C c i,
            yaoShareReceived C I F tw (fun i => (x i, yaoCoins C c i)) i⟩,
          yaoShareOutputs ⟨fun o b => c.key (C.outputs o, b + c.perm (C.outputs o)),
            outputDecoding C c.perm⟩ (C.eval I (yaoInput x))) := by
  have hsc : ProbComp.eval (OracleComp.pi (yaoShareProtocol C I F tw).sampleCoins) =
      (ProbComp.eval (sampleGarblerCoins C K)).map (yaoCoins C) := eval_pi_yaoSampleCoins C I F tw
  rw [Protocol.evalWith_eq, hsc]
  simp only [evalWith_yaoShareSteps, PMF.pure_map, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun c =>
    congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_)))
  fin_cases i
  · rfl
  · exact yaoShareEval_ofGarbled C I F tw c (x 0) (x 1)

private theorem yaoShareReceived_zero (C : Circuit σ (n₀ + n₁) m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : (i : Fin 2) → YaoIn n₀ n₁ i) (c : GarblerCoins C K) :
    (⟨x 0, yaoCoins C c 0, yaoShareReceived C I F tw (fun i => (x i, yaoCoins C c i)) 0⟩ :
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) 0) =
      garblerShareView C (x 0) c := by
  refine PartyView.ext rfl rfl (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _)
    (Prod.ext (Round.received_oracle_ext fun s hs => ?_) rfl))
  fin_cases s
  · rfl
  · simp at hs

/-- Correctness: in every run of `yaoShareProtocol`, the evaluator outputs the active output
labels `(r.2 0).label o (y o)` matching the garbler's output share `r.2 0` and the circuit
value `y = C.eval I (yaoInput x)`. -/
theorem yaoShare_output_of_mem_support [Fintype K] (C : Circuit σ (n₀ + n₁) m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : (i : Fin 2) → YaoIn n₀ n₁ i)
    {r : ((i : Fin 2) → PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) i) ×
      ((i : Fin 2) → YaoShareOut m K i)}
    (hr : r ∈ ((yaoShareProtocol C I F tw).evalWith (batchOTWorld n₁ (K × Bool)) x).support) :
    r.2 1 = fun o => (r.2 0).label o (C.eval I (yaoInput x) o) := by
  rw [evalWith_yaoShare, PMF.mem_support_map_iff] at hr
  obtain ⟨_, -, rfl⟩ := hr
  rfl

private theorem uniform_extend_pair {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [Nonempty γ] (f : α → β) (hf : Function.Injective f) :
    ((PMF.uniformOfFintype (α → γ)).bind fun u =>
      (PMF.uniformOfFintype (β → γ)).map fun v => (Function.extend f u v, u)) =
      (PMF.uniformOfFintype (β → γ)).map fun v => (v, v ∘ f) := by
  have h : ∀ (v : β → γ) (u : α → γ),
      (Function.extend f u v, u) = (Function.extend f u v, Function.extend f u v ∘ f) :=
    fun v u => Prod.ext rfl (Function.extend_comp hf u v).symm
  simp only [← PMF.bind_pure_comp, Function.comp_def, h]
  rw [PMF.bind_comm]
  exact PMF.uniformOfFintype_bind_bind_extend f fun w => PMF.pure (w, w ∘ f)

omit [AddCommGroup K] in
private theorem eval_overrideOutputCoins [Fintype K] [Nonempty K] (C : Circuit σ (n₀ + n₁) m)
    (hOutInj : Function.Injective C.outputs) :
    ((PMF.uniformOfFintype (ABY.YGarblerShare m K)).bind fun g =>
      (ProbComp.eval (sampleGarblerCoins C K)).map fun c =>
        (overrideOutputCoins C g c, g)) =
      (ProbComp.eval (sampleGarblerCoins C K)).map fun c =>
        (c, (⟨fun o b => c.key (C.outputs o, b + c.perm (C.outputs o)),
          outputDecoding C c.perm⟩ : ABY.YGarblerShare m K)) := by
  let eShare : (Fin m → Bool → K) × (Fin m → Bool) ≃ ABY.YGarblerShare m K :=
    { toFun p := ⟨p.1, p.2⟩
      invFun g := (g.key, g.perm)
      left_inv _ := rfl
      right_inv _ := rfl }
  have hinv (gPerm : Fin m → Bool) : Function.Involutive
      (fun (u : Fin m → Bool → K) o b => u o (b + gPerm o)) := fun u =>
    funext fun o => funext fun b => by simp only [add_assoc, BooleanRing.add_self, add_zero]
  let eTwist (gPerm : Fin m → Bool) : Equiv.Perm (Fin m → Bool → K) :=
    (hinv gPerm).toPerm _
  simp only [sampleGarblerCoins, pmf_norm, ProbComp.eval_uniform]
  trans ((PMF.uniformOfFintype (Fin m → Bool)).bind fun gPerm =>
      (PMF.uniformOfFintype (Wire (n₀ + n₁) C.size × Bool → K)).bind fun key =>
        (PMF.uniformOfFintype (Wire (n₀ + n₁) C.size → Bool)).bind fun perm =>
          PMF.pure (GarblerCoins.mk key (Function.extend C.outputs gPerm perm),
            (⟨fun o b => key (C.outputs o, b + gPerm o), gPerm⟩ : ABY.YGarblerShare m K)))
  · rw [← PMF.uniformOfFintype_map_equiv eShare, ← PMF.uniformOfFintype_prod, PMF.map_bind,
      PMF.bind_bind]
    simp only [pmf_norm]
    pmf_swap with gPerm
    let F : (Wire (n₀ + n₁) C.size → Bool → K) × (Fin m → Bool → K) → _ := fun ⟨k, u⟩ =>
      (PMF.uniformOfFintype (Wire (n₀ + n₁) C.size → Bool)).bind fun perm =>
        PMF.pure (GarblerCoins.mk (Function.uncurry k) (Function.extend C.outputs gPerm perm),
          (⟨eTwist gPerm u, gPerm⟩ : ABY.YGarblerShare m K))
    trans (((PMF.uniformOfFintype (Fin m → Bool → K)).bind fun gKey =>
        (PMF.uniformOfFintype (Wire (n₀ + n₁) C.size → Bool → K)).map fun key =>
          (Function.extend C.outputs gKey key, gKey)).bind F)
    · rw [PMF.bind_bind]
      relabel_uniform (eTwist gPerm) with gKey
      relabel_uniform (Equiv.curry (Wire (n₀ + n₁) C.size) Bool K) with key
      simp only [overrideOutputCoins, F, eTwist, Function.Involutive.coe_toPerm,
        hinv gPerm gKey]
      rfl
    · rw [uniform_extend_pair (γ := Bool → K) C.outputs hOutInj, PMF.bind_map]
      relabel_uniform (Equiv.curry (Wire (n₀ + n₁) C.size) Bool K).symm with key
  · pmf_swap with key
    have hperm := congrArg (PMF.map fun (p : (Wire (n₀ + n₁) C.size → Bool) × (Fin m → Bool)) =>
      let (perm, gPerm) := p
      (GarblerCoins.mk key perm,
        (⟨fun o b => key (C.outputs o, b + gPerm o), gPerm⟩ : ABY.YGarblerShare m K)))
      (uniform_extend_pair (γ := Bool) C.outputs hOutInj)
    simp only [pmf_norm, ← PMF.bind_pure_comp, Function.comp_def] at hperm
    exact hperm

/-- Perfect privacy against the garbler: when `C.outputs` is injective, the ideal joint
distribution with `yaoShareGarblerSim` equals the real joint distribution of `yaoShareProtocol`. -/
theorem idealJoint_yaoShare_garbler [Fintype K] (C : Circuit σ (n₀ + n₁) m)
    (hOutInj : Function.Injective C.outputs) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : (i : Fin 2) → YaoIn n₀ n₁ i) :
    ProbComp.eval (idealJoint (yaoShareFunctionality C I) {0} (yaoShareGarblerSim C K) x) =
      (yaoShareProtocol C I F tw).realJoint (batchOTWorld n₁ (K × Bool)) {0} x := by
  let f : GarblerCoins C K × ABY.YGarblerShare m K →
      ((i : ({0} : Finset (Fin 2))) →
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) i) ×
      ((i : Fin 2) → YaoShareOut m K i) := fun ⟨c, g⟩ =>
    (singletonView (garblerShareView C (x 0) c),
      yaoShareOutputs g (C.eval I (yaoInput x)))
  have hreal : (yaoShareProtocol C I F tw).realJoint (batchOTWorld n₁ (K × Bool)) {0} x =
      ((ProbComp.eval (sampleGarblerCoins C K)).map fun c =>
        (c, (⟨fun o b => c.key (C.outputs o, b + c.perm (C.outputs o)),
          outputDecoding C c.perm⟩ : ABY.YGarblerShare m K))).map f := by
    rw [Protocol.realJoint, evalWith_yaoShare, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun c => ?_)
    simp only [Function.comp_apply, Prod.map, id, restrict_singleton, yaoShareReceived_zero, f]
  rw [hreal, ← eval_overrideOutputCoins C hOutInj]
  simp only [idealJoint, yaoShareFunctionality, yaoShareGarblerSim, pmf_norm, ProbComp.eval_uniform,
    f, Finset.restrict, ← PMF.bind_pure_comp, Function.comp_def]
  rfl

/-- A corrupted garbler has advantage zero against every distinguisher when `C.outputs` is
injective. -/
theorem semiHonestAdvantage_yaoShare_garbler [Fintype K] (C : Circuit σ (n₀ + n₁) m)
    (hOutInj : Function.Injective C.outputs) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : (i : Fin 2) → YaoIn n₀ n₁ i)
    (D : ((i : ({0} : Finset (Fin 2))) →
        PartyView (YaoIn n₀ n₁) (YaoCoins C K) (yaoShareSchedule C K) i) ×
      ((i : Fin 2) → YaoShareOut m K i) → ProbComp Bool) :
    semiHonestAdvantage (yaoShareProtocol C I F tw) (batchOTWorld n₁ (K × Bool))
      (yaoShareFunctionality C I) {0} (yaoShareGarblerSim C K) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ x).mpr
    (idealJoint_yaoShare_garbler C hOutInj I F tw x) D

/-! ### Non-Vacuity Witness -/

private example :
    let C : Circuit (fullSignature 2 Bool) (1 + 1) 1 :=
      { size := 1
        program := Program.empty.gate ⟨.fn fun v => xor (v 0) (v 1), ![Wire.input 0, Wire.input 1]⟩
        outputs _ := Wire.gate 0 }
    let F : Bool → Slot C.topology → Bool × Bool := fun k _ => (k, false)
    let x : (i : Fin 2) → YaoIn 1 1 i := Fin.cases (fun _ => true) (fun _ _ => false)
    let D0 : ((i : ({0} : Finset (Fin 2))) →
        PartyView (YaoIn 1 1) (YaoCoins C Bool) (yaoShareSchedule C Bool) i) ×
      ((i : Fin 2) → YaoShareOut 1 Bool i) → ProbComp Bool := fun (_, out) => pure ((out 0).perm 0)
    (∀ r ∈ ((yaoShareProtocol C (fullInterpretation (k := 2)) F id).evalWith
        (batchOTWorld 1 (Bool × Bool)) x).support,
      r.2 1 = fun o => (r.2 0).label o true) ∧
    semiHonestAdvantage (yaoShareProtocol C (fullInterpretation (k := 2)) F id)
        (batchOTWorld 1 (Bool × Bool))
        (yaoShareFunctionality C (fullInterpretation (k := 2))) {0}
        (yaoShareGarblerSim C Bool) x D0 = 0 := by
  intro C F x D0
  have hOutInj : Function.Injective C.outputs := fun a b _ => Subsingleton.elim a b
  have heval : C.eval (fullInterpretation (k := 2)) (yaoInput x) = fun _ => true := by
    funext o
    fin_cases o
    decide
  refine ⟨fun r hr => ?_,
    semiHonestAdvantage_yaoShare_garbler C hOutInj (fullInterpretation (k := 2)) F id x D0⟩
  simpa only [heval] using
    yaoShare_output_of_mem_support C (fullInterpretation (k := 2)) F id x hr

end Cslib.Crypto.Protocols.MPC
