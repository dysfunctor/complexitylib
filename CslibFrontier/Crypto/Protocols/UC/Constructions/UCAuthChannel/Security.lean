/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Defs
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Handlers
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Invariant
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-!
# The authenticated channel from signatures realizes the ideal authenticated channel

This module proves that the protocol `authChannelProtocol`, in the hybrid model of the ideal
signature functionality `fsig`, with its embedded key-registration channel `fauth D.key` and its
unauthenticated wire, realizes the authenticated channel `fauth`. For every set of corrupted
parties and every environment, the execution of the protocol with the dummy adversary and the
execution of `fauth` with the simulator `authChannelSim` have the same output law.

The proof is a simulation with error zero. `authReal` maps a state of the ideal execution to the
state of the protocol execution it stands for, the invariant `AuthChanInv` is kept by every
activation of the ideal execution, and on corresponding states every activation has the same
effect in the two executions (`authIdealNet_spec`, `authReal_sender`, `authReal_receiver`).
`Machine.eval_run_eq_of_kernel` turns these facts into the equality of the output laws.

## Model boundary

The statements are about the pull-based execution model of this library
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`): two fixed parties, static corruption, one
message, and functionalities that the adversary queries. They are library constructions and not the
theorems of [Canetti2004] (August 15, 2004 revision; locator not verified), which obtains
authenticated communication from ideal signatures and registered keys for interactive Turing
machines. Here the embedded key registration `fauth D.key` is part of the protocol machine and is
not a subroutine that can be replaced, the honest parties take their further steps only when the
adversary schedules them (`AuthWireQ.tickSender`, `AuthWireQ.tickReceiver`), and no equivalence
with the interactive Turing machine model of the universal composability framework is claimed. The
signature functionality is ideal: no signature scheme and no computational assumption is involved,
which is why the error is zero. Uniform strict-PPT emulation (`Computational.EmulatesOn`; runtime
work tracked in #11047) requires separate encoding/time certificates and is left to follow-up work;
`authChannel_close` establishes zero-error `Computational.Close` without time bounds.
Multi-message, multi-session and adaptive-corruption channels are tracked in #8377.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authChannel_eq`: the two executions have the same output
  law, for every set of corrupted parties.
* `Cslib.Crypto.Protocols.UC.authChannelProtocol_realizes`: the protocol over `fsig` realizes
  `fauth`.
* `Cslib.Crypto.Protocols.UC.authChannel_close`: closeness of the executions for every adversary.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239; August 15, 2004 revision): authentication from
  signatures and registered keys.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

section Kernel

variable {D : AuthChanDomains} {κ : ℕ} {C : Finset (Fin 2)}

/-- The kernel equation for an activation that is a function of the state in both executions,
when the kernel sends an ideal state to the point mass at its image. -/
private theorem kernel_step_pure {S₁ S₂ R : Type} (φ : S₂ → S₁) (x x' : S₂) (r : R)
    (act : S₁ → PMF (R × S₁)) (ideal : PMF (R × S₂)) (hideal : ideal = PMF.pure (r, x'))
    (hact : act (φ x) = PMF.pure (r, φ x')) :
    (PMF.pure (φ x)).bind act =
      ideal.bind fun y => (PMF.pure (φ y.2)).map fun s₁ => (y.1, s₁) := by
  rw [hideal, PMF.pure_bind, PMF.pure_bind, hact, PMF.pure_map]

/-- The kernel equation for the input of an honest party. -/
private theorem authKernel_input {s : AuthChanSimState} {f : AuthState}
    (hx : AuthChanInv D κ C (s, f)) (i : Fin 2) (hi : i ∉ C) (u : AuthInput) :
    (PMF.pure (authReal D κ C (s, f))).bind (fun s₁ =>
        Machine.closeEval (((authRealMachine D κ C).handle (.inl (i, u))).run s₁)) =
      (Machine.closeEval (((authIdealMachine D κ C).handle (.inl (i, u))).run (s, f))).bind
        fun y => (PMF.pure (authReal D κ C y.2)).map fun s₁ => (y.1, s₁) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨hout, -, hstep⟩ := authReal_sender h0 hx u
    have hI := authIdealMachine_handle_inl_of_notMem D κ C h0 u s f
    rw [hout] at hI
    refine kernel_step_pure (authReal D κ C) (s, f) (s, (AuthState.input D.msg 0 u f).2) none
      _ _ (congrArg Machine.closeEval hI) ?_
    rw [← hstep]
    exact congrArg Machine.closeEval (authRealMachine_handle_sender D κ C h0 u
      (authReal D κ C (s, f)).1 (authReal D κ C (s, f)).2)
  · obtain ⟨p, e, hreal, hclean, hin⟩ := authReal_receiver h1 hx u
    have hI := authIdealMachine_handle_inl_of_notMem D κ C h1 u s f
    rw [hin] at hI
    have hR := authRealMachine_handle_receiver D κ C h1 u p e
    rw [hclean] at hR
    refine kernel_step_pure (authReal D κ C) (s, f) (s, f) (p.output u) _ _
      (congrArg Machine.closeEval hI) ?_
    rw [hreal]
    exact congrArg Machine.closeEval hR

/-- The kernel equation for a network activation. -/
private theorem authKernel_net {s : AuthChanSimState} {f : AuthState}
    (hx : AuthChanInv D κ C (s, f)) (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :
    (PMF.pure (authReal D κ C (s, f))).bind (fun s₁ =>
        Machine.closeEval (((authRealMachine D κ C).handle (.inr (.inr a))).run s₁)) =
      (Machine.closeEval (((authIdealMachine D κ C).handle (.inr (.inr a))).run (s, f))).bind
        fun y => (PMF.pure (authReal D κ C y.2)).map fun s₁ => (y.1, s₁) := by
  obtain ⟨-, hstep⟩ := authIdealNet_spec a hx
  have h1 : (authChanStep D κ C a (authReal D κ C (s, f))).1 =
      (authIdealNet D κ C a (s, f)).1 := (congrArg Prod.fst hstep).trans rfl
  have h2 : (authChanStep D κ C a (authReal D κ C (s, f))).2 =
      authReal D κ C (authIdealNet D κ C a (s, f)).2 := (congrArg Prod.snd hstep).trans rfl
  refine kernel_step_pure (authReal D κ C) (s, f) (authIdealNet D κ C a (s, f)).2
    (Sum.inr (authIdealNet D κ C a (s, f)).1 : AuthChanRealR) _ _
    (congrArg Machine.closeEval (authIdealMachine_handle_net D κ C a s f)) ?_
  rw [← h1, ← h2]
  exact congrArg Machine.closeEval (authRealMachine_handle_net D κ C a
    (authReal D κ C (s, f)).1 (authReal D κ C (s, f)).2)

/-- The kernel equation for every activation of the two execution machines. -/
private theorem authKernel_step (q : (Fin 2 × AuthInput) ⊕ AuthChanRealQ)
    {x : AuthChanSimState × AuthState} (hx : AuthChanInv D κ C x) :
    (PMF.pure (authReal D κ C x)).bind
        (fun s₁ => Machine.closeEval (((authRealMachine D κ C).handle q).run s₁)) =
      (Machine.closeEval (((authIdealMachine D κ C).handle q).run x)).bind
        fun y => (PMF.pure (authReal D κ C y.2)).map fun s₁ => (y.1, s₁) := by
  obtain ⟨s, f⟩ := x
  rcases q with ⟨i, u⟩ | ⟨i, u⟩ | a
  · by_cases hi : i ∈ C
    · exact kernel_step_pure (authReal D κ C) (s, f) (s, f) none _ _
        (congrArg Machine.closeEval (authIdealMachine_handle_inl_of_mem D κ C hi u s f))
        (congrArg Machine.closeEval
          (authRealMachine_handle_inl_of_mem D κ C hi u (authReal D κ C (s, f))))
    · exact authKernel_input hx i hi u
  · exact kernel_step_pure (authReal D κ C) (s, f) (s, f) (Sum.inl none : AuthChanRealR) _ _
      (congrArg Machine.closeEval (authIdealMachine_handle_inr_inl D κ C (i, u) s f))
      (congrArg Machine.closeEval (authRealMachine_handle_inr_inl D κ C i u
        (authReal D κ C (s, f)).1 (authReal D κ C (s, f)).2))
  · exact authKernel_net hx a

/-- The input of an honest party to `fauth` keeps the invariant. -/
private theorem authInv_input {s : AuthChanSimState} {f : AuthState}
    (hx : AuthChanInv D κ C (s, f)) (i : Fin 2) (hi : i ∉ C) (u : AuthInput) :
    AuthChanInv D κ C (s, (AuthState.input D.msg i u f).2) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h0 => (authReal_sender h0 hx u).2.1, fun h1 => ?_⟩
  obtain ⟨p, e, -, -, hin⟩ := authReal_receiver h1 hx u
  rw [hin]
  exact hx

/-- Every activation of the ideal execution keeps the invariant. -/
private theorem authInv_keep (q : (Fin 2 × AuthInput) ⊕ AuthChanRealQ)
    {x : AuthChanSimState × AuthState} (hx : AuthChanInv D κ C x) :
    ∀ y ∈ (Machine.closeEval (((authIdealMachine D κ C).handle q).run x)).support,
      AuthChanInv D κ C y.2 := by
  intro y hy
  obtain ⟨s, f⟩ := x
  rcases q with ⟨i, u⟩ | ⟨i, u⟩ | a
  · by_cases hi : i ∈ C
    · erw [authIdealMachine_handle_inl_of_mem D κ C hi u s f] at hy
      obtain rfl := Machine.mem_support_closeEval_pure.mp hy
      exact hx
    · erw [authIdealMachine_handle_inl_of_notMem D κ C hi u s f] at hy
      obtain rfl := Machine.mem_support_closeEval_pure.mp hy
      exact authInv_input hx i hi u
  · erw [authIdealMachine_handle_inr_inl D κ C (i, u) s f] at hy
    obtain rfl := Machine.mem_support_closeEval_pure.mp hy
    exact hx
  · erw [authIdealMachine_handle_net D κ C a s f] at hy
    obtain rfl := Machine.mem_support_closeEval_pure.mp hy
    exact (authIdealNet_spec a hx).1

private theorem authKernel_init :
    (authRealMachine D κ C).init.eval =
      (authIdealMachine D κ C).init.eval.bind fun x => PMF.pure (authReal D κ C x) := by
  rw [authIdealMachine_init, authRealMachine_init]
  exact (congrArg PMF.pure (authReal_init (D := D) (κ := κ) (C := C)).symm).trans
    (PMF.pure_bind _ fun x => PMF.pure (authReal D κ C x)).symm

end Kernel

/-- Library construction (see the module boundary for the comparison with [Canetti2004]): for all
word domains `D`, every set `C` of corrupted parties, every environment `Z`, every security
parameter `κ`, and every auxiliary input `z`, the output of `Z` has the same law in the execution
of `authChannelProtocol D` over the ideal signature functionality `fsig` with the dummy adversary
and in the execution of `fauth` with the simulator `authChannelSim D`. Nothing is assumed about
`Z`, and the error is zero. -/
theorem eval_exec_authChannel_eq (D : AuthChanDomains) (C : Finset (Fin 2))
    (Z : Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) (κ : ℕ) (z : List Bool) :
    (exec (compose (authChannelProtocol D) fsig.toProtocol) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fauth D.msg).toProtocol (authChannelSim D) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  exact Machine.eval_run_eq_of_kernel (authRealMachine D κ C) (authIdealMachine D κ C)
    (AuthChanInv D κ C) (fun x => PMF.pure (authReal D κ C x))
    (fun q _ hx => authKernel_step q hx) (fun q _ hx y hy => authInv_keep q hx y hy)
    authKernel_init
    (fun x hx => by
      rw [authIdealMachine_init] at hx
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
      exact authChanInv_init)
    (Z κ z)

/-- Library construction (see the module boundary for the comparison with [Canetti2004]): for all
word domains `D`, the protocol `authChannelProtocol D` over the ideal signature functionality `fsig`
realizes the authenticated channel `fauth` in the sense of `Realizes`. For every adversary whose
calls in an activation are bounded by a polynomial there is a simulator with such a bound (`3` via
`authChannelSim D`) such that every polynomial-budgeted environment has advantage zero by
`eval_exec_authChannel_eq`. The bounds count calls, not running time. -/
theorem authChannelProtocol_realizes (D : AuthChanDomains) :
    Realizes (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg) := by
  have h : EmulatesDummyWithin (compose (authChannelProtocol D) fsig.toProtocol)
      (fauth D.msg).toProtocol 3 (fun _ _ => 0) :=
    ⟨authChannelSim D, authChannelSim_polyBounded D, fun C Z pZ _ κ z =>
      le_of_eq ((congrArg
        (fun d => Game.advantage d (exec (fauth D.msg).toProtocol (authChannelSim D) C Z κ z).eval)
        (eval_exec_authChannel_eq D C Z κ z)).trans (Game.advantage_self _))⟩
  exact h.emulatesWithin.emulates fun _ _ => negligible_zero

/-- Library construction (see the module boundary for the comparison with [Canetti2004]): packages
the exact output-law equality `eval_exec_authChannel_eq` via `Computational.Close.of_eval_eq` into
a `ε = 0` `Computational.Close` bound between `authChannelProtocol D` over `fsig` with any
adversary `A` and `fauth` with the composed simulator `compSim (authChannelSim D) A`. No bound on
`A` or `Z` is assumed, and no running-time bound on the simulator is claimed here. -/
theorem authChannel_close (D : AuthChanDomains) {Q R : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) _ _ Q R) (C : Finset (Fin 2))
    (Z : Environment 2 AuthInput (List Bool) Q R) :
    Computational.Close (exec (compose (authChannelProtocol D) fsig.toProtocol) A C Z)
      (exec (fauth D.msg).toProtocol (compSim (authChannelSim D) A) C Z) :=
  Computational.Close.of_eval_eq fun κ z =>
    (congrArg ProbComp.eval (exec_eq_exec_dummy _ A C Z κ z)).trans
      ((eval_exec_authChannel_eq D C (absorbAdversary C A Z) κ z).trans
        (congrArg ProbComp.eval (exec_compSim _ (authChannelSim D) A C Z κ z)).symm)

end Cslib.Crypto.Protocols.UC
