/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.Runtime

/-!
# Zero-entropy full-game clocks with nonempty outputs

Every component is deterministic. Encryption emits one bit, the choice saves the whole
growing public artifact, and the guess reads the actual tagged challenge. Both run on empty
seeds at all depths, including the zero-capacity fallback. The second full-game test gives
the guess machine an exponential allowance on an unreachable challenge tag and supplies
polynomial time and space ceilings for all its participating calls.
-/

namespace CslibFrontierTests.Crypto.ModLeveledGameClock

open Cslib Cslib.Crypto Cslib.Crypto.Homomorphic Cslib.Probability
open Turing.MultiTapeTM Leveled Leveled.ModLeveledGameParameters

private def key (_ : ℕ) (_ : List Bool) : List Bool × List Bool := ([false], [])
private def encrypt (a : ℕ × List Bool × Bool) (_ : List Bool) : List Bool := [a.2.2]
private def choose (a : ℕ × List Bool) (_ : List Bool) : Encryption.ChoiceOut Bool :=
  { msg₀ := false, msg₁ := true, state := a.2 }
private def guess (a : ℕ × List Bool × List Bool) (_ : List Bool) : Bool := a.2.2.getD 1 false

private def scheme : Scheme where
  keyGen n := pure (key n [])
  encrypt n pk b := pure (encrypt (n, pk, b) [])
  decrypt _ _ ct := ct.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

private def adv : Encryption.Adversary where
  choose n word := pure (choose (n, word) [])
  guess n state ct := pure (guess (n, state, ct) [])

private def emptyBudget (_ : ℕ) : ℕ := 0
private def stateLimit (n : ℕ) := publicKeyLengthBound n 0 1 1
private def primitive (n : ℕ) : ModLeveledPrimitiveParameters := ⟨n, 0, n, 0, 0, 0⟩

private theorem keyP : ComputableInPolyTime (fun x => key x.1 x.2)
    (encProd encUnary encBits) (encProd encBits encBits) := .const _
private theorem encP :
    ComputableInPolyTime (fun x => encrypt x.1 x.2) encBitEncryptionSeed
      encBits := by
  have hid := ComputableInPolyTime.id' (encIn := encBitEncryptionSeed)
  exact ComputableInPolyTime.bitsCons hid.fst'.snd'.snd' (.const [])
private theorem chP : ComputableInPolyTime (fun x => choose x.1 x.2) encChooseCoinsInput
    (Encryption.encChoiceOut encBool) :=
  Encryption.encChoiceOut_mk_polyTime encBool
    (ComputableInPolyTime.const (⟨false, true⟩ : MessagePair Bool))
    (ComputableInPolyTime.fst _ _).snd'
private theorem guP : ComputableInPolyTime (fun x => guess x.1 x.2)
    (encProd Encryption.encGuessInput encBits) encBool := by
  have hid := ComputableInPolyTime.id' (encIn := encProd Encryption.encGuessInput encBits)
  exact (ComputableInPolyTime.bitsGetD false).comp (hid.fst'.snd'.snd'.prod (.const 1))

example (world : Bool) : modLeveledGameCoins key encrypt choose guess emptyBudget id emptyBudget
    emptyBudget emptyBudget emptyBudget emptyBudget world 2 [] = world := by
  cases world <;> decide +kernel

-- The saved output increases with chain depth although the choice and guess seeds stay empty.
example :
    let saved := fun n => ((prepare (primitive n) 0 0).choose key encrypt choose [false] []).state
    0 < (saved 0).length ∧ (saved 0).length < (saved 2).length ∧
      (encrypt (0, [false], true) []).length = 1 := by decide +kernel

-- These are the native clocks of the actual four algorithms. The bounds are obtained from
-- certificates for the algorithms above, and all entropy allocations stay zero.
example :
    ∃ (F : ℕ → ℕ) (dk de dc dg : ℕ), PolynomiallyBounded F ∧ ∀ world,
      let run := fun a : ModLeveledAllocatedTape emptyBudget id emptyBudget emptyBudget
        emptyBudget emptyBudget emptyBudget =>
        modLeveledGameCoins key encrypt choose guess emptyBudget id emptyBudget emptyBudget
          emptyBudget emptyBudget emptyBudget world a.n a.tape
      let bound := fun time n => allocatedCost F time (primitive n) 0 0 1 1 (stateLimit n)
        ((2*n+2)^dk) ((8*(n+2))^de) ((8*(n+stateLimit n+2))^dc) ((8*(n+stateLimit n+2))^dg)
      ComputableInOWithOutput run (encModLeveledAllocatedTape emptyBudget id emptyBudget emptyBudget
        emptyBudget emptyBudget emptyBudget) encBool (fun a => bound true a.n)
        (fun a => bound false a.n) ∧
      ∃ (k : ℕ) (S : Type) (_ : Finite S) (machine : Turing.MultiTapePTM k Bool S),
        ∀ n, ∃ t s : ℕ, ProbComp.eval (machine.runClosed t (encUnary n)) =
          (ProbComp.eval (Encryption.game scheme.keyGen scheme.encrypt
            (modLeveledAdversary scheme emptyBudget id emptyBudget adv) world n)).map encBool ∧
          machine.toNTM.RunsInSpace (encUnary n) s := by
  obtain ⟨dk, _, hk⟩ := keyP.exists_degree
  obtain ⟨de, _, he⟩ := encP.exists_degree
  obtain ⟨dc, _, hc⟩ := chP.exists_degree
  obtain ⟨dg, _, hg⟩ := guP.exists_degree
  let ck := fun n => (2*n+2)^dk
  let ce := fun n => (8*(n+2))^de
  let ca := fun d n => (8*(n+stateLimit n+2))^d
  have bounds (n : ℕ) : ModLeveledGuessInput.ComponentBounds scheme adv (primitive n) 1 1 0 0
      (stateLimit n) (ca dc n) (ce n) (ca dg n) choose encrypt
      (fun a => ((encChooseCoinsInput a).length + 1)^dc)
      (fun a => ((encBitEncryptionSeed a).length + 1)^de)
      (fun a => ((encProd Encryption.encGuessInput encBits a).length + 1)^dg) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro k hk
      obtain rfl : k = ([false], []) := by simpa [scheme, key] using hk
      simp [primitive]
    · intro pk _ b
      simp [scheme, encrypt, primitive, BitString.uniformList_zero]
    · intro artifact hlen
      simpa [adv, choose, primitive, stateLimit, BitString.uniformList_zero] using hlen
    · intro artifact hlen seed hseed
      apply Nat.pow_le_pow_left
      simp only [encChooseCoinsInput, length_encProd, encUnary_apply, List.length_replicate,
        encBits_apply, primitive, hseed]
      change (encPublicKey artifact).length ≤ stateLimit n at hlen
      omega
    · intro pk hpk b seed hseed
      apply Nat.pow_le_pow_left
      simp only [encBitEncryptionSeed, encKeyedInput, length_encProd, primitive, encUnary_apply,
        List.length_replicate, encBits_apply, encBool_apply, List.length_cons, List.length_nil] at *
      omega
    · intro state ct hs hct seed hseed
      apply Nat.pow_le_pow_left
      simp only [Encryption.encGuessInput, length_encProd, primitive,
        encUnary_apply, List.length_replicate, encBits_apply, hseed]
      omega
  have keyClocks (n : ℕ) (seed : List Bool) (hseed : seed.length = emptyBudget n) :
      ((encProd encUnary encBits (n, seed)).length + 1)^dk ≤ ck n ∧
        ((encProd encUnary encBits (n, seed)).length + 1)^dk ≤ ck n := by
    have h : (encProd encUnary encBits (n, seed)).length + 1 = 2*n+2 := by
      simp [emptyBudget] at hseed ⊢
      omega
    simp only [h, ck, le_refl, and_self]
  have keyLaw (n : ℕ) : ProbComp.eval (scheme.keyGen n) =
      (BitString.uniformList (emptyBudget n)).map (key n) := by
    simp [scheme, emptyBudget, BitString.uniformList_zero]
  have prep := computableInPolyTime_sampleInput (i := emptyBudget) (D := id) (C := emptyBudget)
    (qK := emptyBudget) (qE := emptyBudget) (qCh := emptyBudget) (qGu := emptyBudget)
    (.const _) .id' (.const _) (.const _) (.const _) (.const _) (.const _)
  obtain ⟨_, _, hp⟩ := prep.exists_degree
  obtain ⟨_, _, paid⟩ := exists_modLeveledGameMachine_of_bounded_domains
  obtain ⟨_, _, _, _, preparer, _, hw⟩ := paid scheme adv key encrypt choose guess
    emptyBudget id emptyBudget emptyBudget emptyBudget emptyBudget emptyBudget
    (fun _ => 1) (fun _ => 1) stateLimit _ _ _ _ _ _ _ _
    ck ck ce ce (ca dc) (ca dc) (ca dg) (ca dg) _ _ hp.inO hk.inO he.inO hc.inO hg.inO
    keyLaw keyClocks bounds bounds (fun _ _ _ _ _ => by simp [adv, emptyBudget])
  obtain ⟨F, hF, run⟩ := exists_modLeveledGame_replay_bound_of_bounded_domains
  refine ⟨F, dk, de, dc, dg, hF, fun world => ⟨?_, ?_⟩⟩
  · exact run scheme adv key encrypt choose guess emptyBudget id emptyBudget emptyBudget
      emptyBudget emptyBudget emptyBudget (fun _ => 1) (fun _ => 1) stateLimit _ _ _ _ _ _ _ _
      ck ck ce ce (ca dc) (ca dc) (ca dg) (ca dg) hk.inO he.inO hc.inO hg.inO
      keyLaw keyClocks bounds bounds world
  · obtain ⟨_, _, _, _, replay, hrun⟩ := hw world
    exact ⟨_, _, inferInstance, Turing.MultiTapePTM.sampleAndReplay preparer replay,
      fun n => ⟨_, _, (hrun n).2.1, (hrun n).2.2⟩⟩

/-- The same clock is polynomial on every true game call and needlessly large on an absent tag. -/
private def guessClock (d : ℕ) (a : (ℕ × List Bool × List Bool) × List Bool) : ℕ :=
  let ((n, _, ct), _) := a
  ((encProd Encryption.encGuessInput encBits a).length + 1)^d +
    if ct.headD true then 2^n else 0

example (d n : ℕ) : 2^n ≤ guessClock d ((n, [], [true]), []) := by
  simp [guessClock]

private def saved : List Bool := encPublicKey ([[false]], [])

private def alternateEncrypt (extra : List Bool) (a : ℕ × List Bool × Bool) (_ : List Bool) :=
  if a.2.1.getD 0 false then extra else [a.2.2]

private def alternateChoose (extra : List Bool) (a : ℕ × List Bool) (_ : List Bool) :
    Encryption.ChoiceOut Bool :=
  { msg₀ := false, msg₁ := true, state := if a.2.getD 0 false then [] else extra }

private def alternateScheme (extra : List Bool) : Scheme :=
  { scheme with encrypt := fun n pk b => pure (alternateEncrypt extra (n, pk, b) []) }

private def alternateAdversary (extra : List Bool) : Encryption.Adversary :=
  { choose := fun n pk => pure (alternateChoose extra (n, pk) [])
    guess := fun n state ct => pure (if ct.headD true then !(guess (n, state, ct) [])
      else guess (n, state, ct) []) }

-- The original guess deliberately disagrees with its fair evaluator on the absent tag.
example (n : ℕ) (extra : List Bool) :
    ¬ GameCall.samplerLaw (alternateScheme extra) (alternateAdversary extra) key
      (alternateEncrypt extra) (alternateChoose extra) guess emptyBudget emptyBudget
      emptyBudget emptyBudget (.guess ((n, [], [true]), [])) := by
  intro h
  have atTrue := congrArg (fun μ : PMF Bool => μ true) h
  simp [alternateAdversary, emptyBudget, BitString.uniformList_zero, guess, PMF.pure_apply]
    at atTrue

private theorem alternateEncP (extra : List Bool) :
    ComputableInPolyTime (fun x => alternateEncrypt extra x.1 x.2) encBitEncryptionSeed
      encBits := by
  have hid := ComputableInPolyTime.id' (encIn := encBitEncryptionSeed)
  have ht := (ComputableInPolyTime.bitsGetD false).comp (hid.fst'.snd'.fst'.prod (.const 0))
  exact ComputableInPolyTime.ite' ht (.const extra)
    (ComputableInPolyTime.bitsCons hid.fst'.snd'.snd' (.const []))

private theorem alternateChP (extra : List Bool) :
    ComputableInPolyTime (fun x => alternateChoose extra x.1 x.2) encChooseCoinsInput
      (Encryption.encChoiceOut encBool) := by
  have hid := ComputableInPolyTime.id' (encIn := encChooseCoinsInput)
  have ht := (ComputableInPolyTime.bitsGetD false).comp (hid.fst'.snd'.prod (.const 0))
  exact Encryption.encChoiceOut_mk_polyTime encBool
    (ComputableInPolyTime.const (⟨false, true⟩ : MessagePair Bool))
    (ComputableInPolyTime.ite' ht (.const []) (.const extra))

-- The previous rectangular output hypothesis would charge the unreachable artifact and key.
example (n L V : ℕ) (extra : List Bool)
    (h : ModLeveledGuessInput.ComponentLaws (alternateScheme extra) (alternateAdversary extra)
      ⟨n, 0, 0, 0, 0, 0⟩ 1 L 0 V (alternateChoose extra) (alternateEncrypt extra)) :
    extra.length ≤ V ∧ extra.length ≤ L := by
  have c := h.choose ([], []) (by change 1 ≤ 7 + 0 * _; omega)
  have e := h.encrypt [true] (by decide) false
  exact ⟨c.2 { msg₀ := false, msg₁ := true, state := extra } (by
      change _ ∈ (ProbComp.eval (pure
        ({ msg₀ := false, msg₁ := true, state := extra } : Encryption.ChoiceOut Bool))).support
      simp),
    e.2 extra (by simp [alternateScheme, alternateEncrypt])⟩

private theorem zeroTrace (extra : List Bool) (n : ℕ) (world : Bool) :
    replayCalls key (alternateEncrypt extra) (alternateChoose extra) world
      (prepare ⟨n, 0, 0, 0, 0, 0⟩ 0 0, []) =
      [.key (n, []), .choose ((n, saved), []), .encrypt ((n, [false], world), []),
        .guess ((n, [], [false, world]), [])] := by
  cases world <;> rfl

private theorem zeroTrace_allocated (extra : List Bool) (world : Bool)
    (a : ModLeveledAllocatedTape emptyBudget emptyBudget emptyBudget emptyBudget emptyBudget
      emptyBudget emptyBudget) :
    replayCalls key (alternateEncrypt extra) (alternateChoose extra) world
      (ModLeveledAllocatedTape.toReplay a) =
      [.key (a.n, []), .choose ((a.n, saved), []), .encrypt ((a.n, [false], world), []),
        .guess ((a.n, [], [false, world]), [])] := by
  have hz : a.tape.length = 0 := a.length_eq
  change replayCalls _ _ _ _ (prepare _ _ _, a.tape) = _
  rw [List.length_eq_zero_iff.mp hz]
  exact zeroTrace extra a.n world

private def rowClock {α : Type} (enc : α ↪ List Bool) (d : ℕ) (v : α) : ℕ :=
  ((enc v).length + 1)^d

private def cap (d n : ℕ) := (16 * (n + saved.length + 2))^d

private theorem traceClock (extra : List Bool) (dk de dc dg n : ℕ) (world : Bool) (call : GameCall)
    (hc : call ∈ replayCalls key (alternateEncrypt extra) (alternateChoose extra) world
      (prepare ⟨n, 0, 0, 0, 0, 0⟩ 0 0, [])) :
    GameCall.charge (rowClock (encProd encUnary encBits) dk) (rowClock encBitEncryptionSeed de)
      (rowClock encChooseCoinsInput dc) (guessClock dg) call ≤
      GameCall.ceiling (cap dk n) (cap de n) (cap dc n) (cap dg n) call := by
  rw [zeroTrace] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [GameCall.charge, GameCall.ceiling, rowClock, guessClock, List.headD_cons,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero, cap] <;>
    apply Nat.pow_le_pow_left <;>
    simp only [encBitEncryptionSeed, encChooseCoinsInput, Encryption.encGuessInput, encKeyedInput,
      length_encProd, encBool_apply, encUnary_apply, encBits_apply, List.length_replicate,
      List.length_nil, List.length_cons] <;> omega

-- An unreachable exponential allowance is present in the native guess certificate in both
-- resources. Unreachable outputs may also have any length. Each actual encryption emits
-- exactly one bit, and the actual choice saves the empty word.
example (extra : List Bool) :
    ∃ (F : ℕ → ℕ) (dk de dc dg : ℕ), PolynomiallyBounded F ∧ ∀ world,
      let budget := fun time n => allocatedCost F time ⟨n, 0, 0, 0, 0, 0⟩ 0 0 1 1 0
        (cap dk n) (cap de n) (cap dc n) (cap dg n)
      ComputableInOWithOutput (fun a : ModLeveledAllocatedTape emptyBudget emptyBudget emptyBudget
          emptyBudget emptyBudget emptyBudget emptyBudget =>
        modLeveledGameCoins key (alternateEncrypt extra) (alternateChoose extra) guess
          emptyBudget emptyBudget emptyBudget emptyBudget emptyBudget emptyBudget emptyBudget
          world a.n a.tape)
        (encModLeveledAllocatedTape emptyBudget emptyBudget emptyBudget emptyBudget
          emptyBudget emptyBudget emptyBudget) encBool (fun a => budget true a.n)
          (fun a => budget false a.n) ∧
      ∃ (k : ℕ) (S : Type) (_ : Finite S) (machine : Turing.MultiTapePTM k Bool S),
        ∀ n, ∃ t s : ℕ, ProbComp.eval (machine.runClosed t (encUnary n)) =
          (ProbComp.eval (Encryption.game (alternateScheme extra).keyGen
            (alternateScheme extra).encrypt
            (modLeveledAdversary (alternateScheme extra) emptyBudget emptyBudget emptyBudget
              (alternateAdversary extra)) world n)).map encBool ∧
          machine.toNTM.RunsInSpace (encUnary n) s := by
  obtain ⟨dk, _, hk⟩ := keyP.exists_degree
  obtain ⟨de, _, he⟩ := (alternateEncP extra).exists_degree
  obtain ⟨dc, _, hc⟩ := (alternateChP extra).exists_degree
  obtain ⟨dg, _, hg⟩ := guP.exists_degree
  have hg' :
    ComputableInOWithOutput (fun a => guess a.1 a.2) (encProd Encryption.encGuessInput encBits)
      encBool (guessClock dg) (guessClock dg) :=
    hg.inO.mono_le (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_right _ _)
  have outputs (world : Bool) (a : ModLeveledAllocatedTape emptyBudget emptyBudget emptyBudget
      emptyBudget emptyBudget emptyBudget emptyBudget) (c : GameCall)
      (h : c ∈ replayCalls key (alternateEncrypt extra) (alternateChoose extra) world
        (ModLeveledAllocatedTape.toReplay a)) :
      GameCall.outputBound key (alternateEncrypt extra) (alternateChoose extra) 1 0 1 0 c := by
    have hz : a.tape.length = 0 := a.length_eq
    change c ∈ replayCalls key (alternateEncrypt extra) (alternateChoose extra) world
      (prepare ⟨a.n, 0, 0, 0, 0, 0⟩ 0 0, a.tape) at h
    rw [List.length_eq_zero_iff.mp hz, zeroTrace] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      first | exact ⟨le_rfl, le_rfl⟩ | exact le_rfl | trivial
  have sampler (world : Bool) (a : ModLeveledAllocatedTape emptyBudget emptyBudget emptyBudget
      emptyBudget emptyBudget emptyBudget emptyBudget) (c : GameCall)
      (h : c ∈ replayCalls key (alternateEncrypt extra) (alternateChoose extra) world
        (ModLeveledAllocatedTape.toReplay a)) :
      GameCall.samplerLaw (alternateScheme extra) (alternateAdversary extra) key
        (alternateEncrypt extra) (alternateChoose extra) guess emptyBudget emptyBudget
        emptyBudget emptyBudget c := by
    have hz : a.tape.length = 0 := a.length_eq
    change c ∈ replayCalls key (alternateEncrypt extra) (alternateChoose extra) world
      (prepare ⟨a.n, 0, 0, 0, 0, 0⟩ 0 0, a.tape) at h
    rw [List.length_eq_zero_iff.mp hz, zeroTrace] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [GameCall.samplerLaw, alternateScheme, alternateAdversary, scheme, emptyBudget,
        BitString.uniformList_zero]
  have clocks (world : Bool) (a : ModLeveledAllocatedTape emptyBudget emptyBudget emptyBudget
      emptyBudget emptyBudget emptyBudget emptyBudget) (call : GameCall)
      (h : call ∈ replayCalls key (alternateEncrypt extra) (alternateChoose extra) world
        (prepare ⟨a.n, 0, 0, 0, 0, 0⟩ 0 0, a.tape)) :
      let small := GameCall.ceiling (cap dk a.n) (cap de a.n) (cap dc a.n) (cap dg a.n) call
      let actual := GameCall.charge (rowClock (encProd encUnary encBits) dk)
        (rowClock encBitEncryptionSeed de) (rowClock encChooseCoinsInput dc) (guessClock dg) call
      actual ≤ small ∧ actual ≤ small := by
    have hz : a.tape.length = 0 := a.length_eq
    rw [List.length_eq_zero_iff.mp hz] at h
    have hc := traceClock extra dk de dc dg a.n world call h
    exact ⟨hc, hc⟩
  have prep := computableInPolyTime_sampleInput (i := emptyBudget) (D := emptyBudget)
    (C := emptyBudget) (qK := emptyBudget) (qE := emptyBudget) (qCh := emptyBudget)
    (qGu := emptyBudget) (.const _) (.const _) (.const _) (.const _) (.const _) (.const _)
    (.const _)
  obtain ⟨_, _, hp⟩ := prep.exists_degree
  obtain ⟨_, _, paid⟩ := exists_modLeveledGameMachine_of_component_clocks
  obtain ⟨_, _, _, _, preparer, _, hw⟩ := paid (alternateScheme extra)
    (alternateAdversary extra) key
    (alternateEncrypt extra) (alternateChoose extra) guess
    emptyBudget emptyBudget emptyBudget emptyBudget emptyBudget emptyBudget emptyBudget
    (fun _ => 1) (fun _ => 1) emptyBudget _ _ _ _ _ _ _ _
    (cap dk) (cap dk) (cap de) (cap de) (cap dc) (cap dc) (cap dg) (cap dg) _ _
    hp.inO hk.inO he.inO hc.inO hg' outputs clocks sampler
  obtain ⟨F, hF, run⟩ := exists_modLeveledGame_replay_bound
  refine ⟨F, dk, de, dc, dg, hF, fun world => ⟨?_, ?_⟩⟩
  · exact run key (alternateEncrypt extra) (alternateChoose extra) guess
      emptyBudget emptyBudget emptyBudget emptyBudget
      emptyBudget emptyBudget emptyBudget (fun _ => 1) (fun _ => 1) emptyBudget
      _ _ _ _ _ _ _ _ (cap dk) (cap dk) (cap de) (cap de) (cap dc) (cap dc) (cap dg) (cap dg)
      hk.inO he.inO hc.inO hg' outputs clocks world
  · obtain ⟨_, _, _, _, replay, hrun⟩ := hw world
    exact ⟨_, _, inferInstance, Turing.MultiTapePTM.sampleAndReplay preparer replay,
      fun n => ⟨_, _, (hrun n).2.1, (hrun n).2.2⟩⟩


section Positive

private def one (_ : ℕ) := 1
private def positiveKey (_ : ℕ) (_ : List Bool) : List Bool × List Bool := ([false], [true])
private abbrev FullTape := ModLeveledAllocatedTape one one one one one one one
private def positiveParameters (n : ℕ) := prepare ⟨n, 1, 1, 1, 1, 1⟩ 1 1
private def width := modLeveledGameCoinBudget 1 1 1 1 1 1 1

-- Both real link worlds occur in this 11-bit allocation. The scalar saved-state and resource
-- ceilings are the actual finite peaks, so the user supplies no bounds on other artifacts.
example (world : Bool) :
    ∃ T S : FullTape → ℕ, ComputableInOWithOutput (fun a : FullTape =>
      modLeveledGameCoins positiveKey encrypt choose guess one one one one one one one world
        a.n a.tape) (encModLeveledAllocatedTape one one one one one one one) encBool T S := by
  have positiveKeyP : ComputableInPolyTime (fun x => positiveKey x.1 x.2)
      (encProd encUnary encBits) (encProd encBits encBits) := .const _
  obtain ⟨dk, _, hk⟩ := positiveKeyP.exists_degree
  obtain ⟨de, _, he⟩ := encP.exists_degree
  obtain ⟨dc, _, hc⟩ := chP.exists_degree
  obtain ⟨dg, _, hg⟩ := guP.exists_degree
  let peak := fun n => peakCharge positiveKey encrypt choose (positiveParameters n) width
  let K := rowClock (encProd encUnary encBits) dk
  let E := rowClock encBitEncryptionSeed de
  let C := rowClock encChooseCoinsInput dc
  let G := rowClock (encProd Encryption.encGuessInput encBits) dg
  let k := fun n => peak n (GameCall.charge K 0 0 0)
  let e := fun n => peak n (GameCall.charge 0 E 0 0)
  let c := fun n => peak n (GameCall.charge 0 0 C 0)
  let g := fun n => peak n (GameCall.charge 0 0 0 G)
  let savedLength := GameCall.charge 0 0 (fun a => (choose a.1 a.2).state.length) 0
  let V := fun n => peak n savedLength
  have outputs (w : Bool) (a : FullTape) (call : GameCall)
      (hm : call ∈ replayCalls positiveKey encrypt choose w (positiveParameters a.n, a.tape)) :
      GameCall.outputBound positiveKey encrypt choose 1 1 1 (V a.n) call := by
    cases call with
    | key => exact ⟨le_rfl, le_rfl⟩
    | encrypt => exact le_rfl
    | guess => trivial
    | choose arg =>
      exact (peakCharge_le_iff positiveKey encrypt choose (positiveParameters a.n) width
        savedLength _).mp le_rfl w a.tape a.length_eq _ hm
  have clocks (w : Bool) (a : FullTape) (call : GameCall)
      (hm : call ∈ replayCalls positiveKey encrypt choose w (positiveParameters a.n, a.tape)) :
      let b := GameCall.ceiling (k a.n) (e a.n) (c a.n) (g a.n) call
      let r := GameCall.charge K E C G call
      r ≤ b ∧ r ≤ b := by
    have h := charge_le_participating_peaks positiveKey encrypt choose (positiveParameters a.n)
      width K E C G w a.tape a.length_eq call hm
    exact ⟨h, h⟩
  obtain ⟨_, _, run⟩ := exists_modLeveledGame_replay_bound
  exact ⟨_, _, run positiveKey encrypt choose guess one one one one one one one one one V
    K K E E C C G G k k e e c c g g hk.inO he.inO hc.inO hg.inO outputs clocks world⟩

example (world : Bool) :
    let run := modLeveledGameCoins positiveKey encrypt choose guess one one one one one one one
      world 3
    run (List.replicate width false) = false ∧ run (List.replicate width true) = true := by
  cases world <;> decide +kernel

end Positive

end CslibFrontierTests.Crypto.ModLeveledGameClock
