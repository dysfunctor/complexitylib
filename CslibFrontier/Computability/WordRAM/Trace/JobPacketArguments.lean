/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobLiteralPacket
public import CslibFrontier.Computability.WordRAM.Record
public import CslibFrontier.Computability.WordRAM.Trace.JobEmissionRename
import all CslibFrontier.Computability.WordRAM.Trace.JobLiteralPacket
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-! # Materialize the clipping fields for the native packet issuer -/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.LiteralPacket

private abbrev cursor : Fin 10 := 8
private abbrev one : Fin 10 := 9

/-- The packet continues in the low eight registers of the writer's bank. -/
abbrev issuerBank : Fin 8 ↪ Fin 10 :=
  ⟨Fin.castAdd 2, Fin.castAdd_injective 8 2⟩

/-- The inputs are the header address and length, followed by the active description
length, word width, bucket base and size, padding and literal base. -/
@[expose] def argumentInput (mem : ℕ → ℕ) (metadataBase bits : ℕ) (a : Args) : Data 10 :=
  ⟨![metadataBase, bits, a.length, a.width, a.base, a.size, a.pad, a.source, 0, 0], mem⟩

/-- Store field registers at consecutive addresses with exact, nonwrapping increments. -/
def writeFields {r : ℕ} (cursor one : Fin r) :
    (n : ℕ) → (Fin (n + 1) → Fin r) → Code .exact r
  | 0, fields => .op (.store cursor (fields 0))
  | n + 1, fields => .seq (.op (.store cursor (fields 0))) <|
    .seq (.op (.exactBin .add cursor cursor one))
      (writeFields cursor one n (fun j => fields j.succ))

/-- A nonempty vector of field registers stores in two ticks per successor and one
tick for the first field, with all noncursor registers preserved. -/
theorem writeFields_exec {w r : ℕ} (cursor one : Fin r) (hOneNe : one ≠ cursor)
    (n : ℕ) (fields : Fin (n + 1) → Fin r) (x : Data r) (addr : ℕ)
    (hCursor : x.regs cursor = addr) (hOne : x.regs one = 1)
    (ha : Fits w (addr + n)) (hFields : ∀ i, fields i ≠ cursor) :
    ∃ y, Exec w (writeFields cursor one n fields) x y (2 * n + 1) ∧
      y.mem = writeWords x.mem addr (fun j => x.regs (fields j)) ∧
      ∀ i, i ≠ cursor → y.regs i = x.regs i := by
  induction n generalizing x addr with
  | zero =>
    let y := x.write addr (x.regs (fields 0))
    have hh : Exec w (writeFields cursor one 0 fields) x y 1 := by
      apply Exec.op
      simp only [Op.eval, hCursor, y]
    exact ⟨y, hh, writeWords_cons x.mem addr (fun j : Fin 1 => x.regs (fields j)),
      fun _ _ => rfl⟩
  | succ n ih =>
    let z := x.write addr (x.regs (fields 0))
    let b := z.set cursor (addr + 1)
    have hs : Exec w (.op (.store cursor (fields 0)) : Code .exact r) x z 1 := by
      apply Exec.op
      simp only [Op.eval, hCursor, z]
    have hb : Exec w (.op (.exactBin .add cursor cursor one)) z b 1 := by
      have hPos : z.regs cursor = addr := hCursor
      have hOne' : z.regs one = 1 := hOne
      have hNext : Fits w (addr + 1) := ha.of_le (by omega)
      wram_exec [hPos, hOne', hNext]
    have hCursor' : b.regs cursor = addr + 1 := by simp [b]
    have hOne' : b.regs one = 1 := by
      simp only [b, Data.set_regs, Function.update_of_ne hOneNe, z,
        Data.write_regs, hOne]
    obtain ⟨y, hy, hm, hr⟩ := ih (fun j => fields j.succ) b (addr + 1) hCursor' hOne'
      (ha.of_le (by omega)) (fun i => hFields i.succ)
    have hFrame (i : Fin r) (hi : i ≠ cursor) : b.regs i = x.regs i :=
      Function.update_of_ne hi ..
    have hMem : y.mem = writeWords x.mem addr (fun j => x.regs (fields j)) := by
      have he : (fun j : Fin (n + 1) => b.regs (fields j.succ)) =
          fun j => x.regs (fields j.succ) := funext fun j => hFrame _ (hFields j.succ)
      rw [hm, he]
      exact writeWords_cons x.mem addr (fun i : Fin (n + 2) => x.regs (fields i))
    refine ⟨y, ?_, hMem, fun i hi => (hr i hi).trans (hFrame i hi)⟩
    rw [show 2 * (n + 1) + 1 = 1 + (1 + (2 * n + 1)) by omega]
    exact hs.seq (hb.seq hy)

private def setup : Code .exact 10 :=
  .seq (.op (.const one 1)) (.op (.exactBin .add cursor 0 1))

private def finish : Code .exact 10 :=
  .seq (.op (.copy 2 0)) <|
  .seq (.op (.copy 3 1)) <|
  .seq (.op (.const 0 0)) <|
  .seq (.op (.copy 1 one)) <|
  .seq (.op (.copy 4 one)) <|
  .seq (.op (.copy 5 0)) <|
  .seq (.op (.copy 6 0)) (.op (.copy 7 0))

/-- Write the six adjacent clipping cells, then initialize the packet reader's low bank. -/
def writeArgumentCode : Code .exact 10 :=
  .seq setup (.seq (writeFields cursor one 5 (fun j => Fin.castAdd 2 (Fin.natAdd 2 j))) finish)

private theorem finish_exec {w : ℕ} (x : Data 10) (metadataBase bits : ℕ)
    (h0 : x.regs 0 = metadataBase) (h1 : x.regs 1 = bits) (ho : x.regs one = 1) :
    ∃ y, Exec w finish x y 8 ∧ y.comap issuerBank = initial x.mem metadataBase bits := by
  have hZero := fits_zero w
  let core := (((x.set 2 metadataBase).set 3 bits).set 0 0).set 1 1
  let y := (((core.set 4 1).set 5 0).set 6 0).set 7 0
  refine ⟨y, ?_, ?_⟩
  · wram_exec [finish, h0, h1, ho, hZero]
  · apply Data.ext
    · funext j
      fin_cases j <;> simp [Data.comap_regs, y, core, initial]
    · rfl

/-- Starting in the actual public scalar registers, the 21-tick native writer supplies
the packet reader's entire initialized bank and its six memory cells. -/
theorem writeArguments_exec {w metadataBase bits : ℕ} (a : Args) (mem : ℕ → ℕ)
    (hEnd : Fits w (metadataBase + bits + 5)) :
    let x := argumentInput mem metadataBase bits a
    let out := writeWords mem (metadataBase + bits) a.image
    ∃ y, Exec w writeArgumentCode x y 21 ∧ y.comap issuerBank = initial out metadataBase bits ∧
      y.mem = out := by
  intro x out
  let x₁ := (x.set one 1).set cursor (metadataBase + bits)
  have hFit : Fits w (metadataBase + bits) := hEnd.of_le (by omega)
  have hOne : Fits w 1 := hEnd.of_le (by omega)
  have h0 : x.regs 0 = metadataBase := rfl
  have h1 : x.regs 1 = bits := rfl
  have hSet : Exec w setup x x₁ 2 := by
    wram_exec [setup, hFit, hOne, h0, h1]
  let fields : Fin 6 → Fin 10 := Fin.castAdd 2 ∘ Fin.natAdd 2
  have hFields (i : Fin 6) : fields i ≠ cursor := by
    intro he
    have hv : 2 + i.val = 8 := congrArg Fin.val he
    omega
  have xOne : x₁.regs one = 1 := by
    simp only [x₁, Data.set_regs, Function.update_of_ne (by decide : one ≠ cursor),
      Function.update_self]
  have xCursor : x₁.regs cursor = metadataBase + bits := by simp only [x₁, Data.set_regs,
    Function.update_self]
  have xFrame (i : Fin 10) (hi : i ≠ cursor) (hj : i ≠ one) : x₁.regs i = x.regs i := by
    simp only [x₁, Data.set_regs, Function.update_of_ne hi, Function.update_of_ne hj]
  obtain ⟨y, hy, hm, hr⟩ :=
    writeFields_exec cursor one (by decide) 5 fields x₁ _ xCursor xOne hEnd hFields
  have he : (fun i => x₁.regs (fields i)) = a.image := by
    funext i
    rw [xFrame _ (hFields i) (by
      intro hEq
      have hv : 2 + i.val = 9 := congrArg Fin.val hEq
      omega)]
    fin_cases i <;> rfl
  have hMem : y.mem = out := hm.trans (congrArg (writeWords mem (metadataBase + bits)) he)
  obtain ⟨z, hz, hBank⟩ := finish_exec y metadataBase bits
    ((hr 0 (by decide)).trans ((xFrame 0 (by decide) (by decide)).trans h0))
    ((hr 1 (by decide)).trans ((xFrame 1 (by decide) (by decide)).trans h1))
    ((hr one (by decide)).trans xOne)
  have hFinal : z.mem = out := (congrArg Data.mem hBank).trans hMem
  exact ⟨z, hSet.seq (hy.seq hz), hMem ▸ hBank, hFinal⟩

/-- Install the argument writer and the mixed packet issuer at successive absolute labels. -/
def codeWithArgs {r : ℕ} (bank : Fin 10 ↪ Fin r) (pc ret : ℕ) :
    List (Instruction .exact r) :=
  ((writeArgumentCode.rename bank).assemble pc).map Instruction.native ++
    (code (pc + writeArgumentCode.size) ret).map (Instruction.rename (issuerBank.trans bank))

private theorem writeWords_before {k addr j : ℕ} (mem : ℕ → ℕ) (words : Fin k → ℕ)
    (hj : j < addr) : writeWords mem addr words j = mem j :=
  writeWords_of_not_owns (fun live => (Nat.not_le_of_gt hj) live.1)

/-- In the actual mixed caller, the scalar writer removes both the argument-memory
and issuer-register hypotheses. It changes only the six clipping cells. -/
theorem emit_packet_with_args {r w pc ret metadataBase : ℕ}
    (prog : List (Instruction .exact r)) (bank : Fin 10 ↪ Fin r) (x : Data r)
    (mem : ℕ → ℕ) (header : List Bool) (args : Args)
    (placed : Cslib.Program.Contains prog pc (codeWithArgs bank pc ret))
    (hInput : x.comap bank = argumentInput mem metadataBase header.length args)
    (hMeta : ∀ j : Fin header.length, mem (metadataBase + j.val) = header[j.val].toNat)
    (hHeadFit : Fits w (metadataBase + header.length + 5))
    (hBaseFit : Fits w (args.base + args.size))
    (hSource : Fits w (args.source + args.length)) (hWidth : args.width = w)
    (hSeparate : args.source + args.length ≤ metadataBase + header.length)
    (hLiteral : ∀ j < args.length, Fits w (mem (args.source + j))) :
    let scanned := Compiler.Butterfly.LiteralSlices.count args.pad args.length args.base args.size
    let first := Compiler.Butterfly.LiteralSlices.cut args.pad args.length args.base
    let job := header ++ WordEmitter.tagBits
      (WordEmitter.payload mem (args.source + first) w scanned) ++ [false]
    ∃ y ticks, ticks ≤ 14 * header.length + (7 * w + 8) * scanned + 55 ∧
      Emission w prog ⟨pc, x⟩ ⟨ret, y⟩ ticks (encode [job]) ∧
      y.mem = writeWords mem (metadataBase + header.length) args.image ∧
      (∀ j, (∀ i, bank i ≠ j) → y.regs j = x.regs j) := by
  intro scanned first job
  let dst := metadataBase + header.length
  let out := writeWords mem dst args.image
  let next := pc + writeArgumentCode.size
  let packetBank := issuerBank.trans bank
  let before := List.replicate next (.native (.halt 0) : Instruction .exact 8)
  change Cslib.Program.Contains prog pc
    (((writeArgumentCode.rename bank).assemble pc).map Instruction.native ++
      (code next ret).map (Instruction.rename packetBank)) at placed
  have hPlaced : Cslib.Program.Contains prog next
      ((code next ret).map (Instruction.rename packetBank)) := by
    have h := placed.append_right
    simpa only [List.length_map, Code.length_assemble, Code.size_rename, next] using h
  obtain ⟨a, ha, hBank, _⟩ := writeArguments_exec args mem hHeadFit
  let b := a.extend bank x
  have hWriter : Emission w prog ⟨pc, x⟩ ⟨next, b⟩ 21 [] := by
    have hRun := (hInput.symm ▸ ha).rename bank.injective
    have hEmit := Emission.assemble hRun placed.append_left
    simpa only [Code.size_rename] using hEmit
  have hBox : b.comap packetBank = initial out metadataBase header.length := by
    change (b.comap bank).comap issuerBank = _
    rw [Data.comap_extend bank.injective]
    exact hBank
  have hMeta' (j : Fin header.length) : out (metadataBase + j.val) = header[j.val].toNat := by
    have hj := j.isLt
    exact (writeWords_before mem _ (by omega : metadataBase + j.val < dst)).trans (hMeta j)
  have hLiteral' (j : ℕ) (hj : j < args.length) : Fits w (out (args.source + j)) := by
    change Fits w (writeWords mem dst args.image (args.source + j))
    rw [writeWords_before mem _ (by omega : args.source + j < dst)]
    exact hLiteral j hj
  have hPayload : WordEmitter.payload out (args.source + first) w scanned =
      WordEmitter.payload mem (args.source + first) w scanned := by
    unfold WordEmitter.payload
    congr 1
    apply congrArg List.ofFn
    funext i
    have hEnd : first + scanned ≤ args.length := Compiler.Butterfly.LiteralSlices.end_le ..
    have hi := i.isLt
    exact congrArg (fun v => WordEmitter.digits v w)
      (writeWords_before mem args.image (by omega : args.source + first + i.val < dst))
  obtain ⟨z, ticks, hCost, hz, hZmem⟩ := emit_packet (ret := ret) before [] out header args
    hMeta' (fun j => writeWords_add_fin mem dst args.image j)
    hHeadFit hBaseFit hSource hWidth hLiteral'
  change Emission w (before ++ code before.length ret ++ [])
    ⟨before.length, initial out metadataBase header.length⟩ ⟨ret, z⟩ ticks
    (encode [header ++ WordEmitter.tagBits (WordEmitter.payload out (args.source + first) w
      scanned) ++ [false]]) at hz
  have hz' : Emission w (before ++ code next ret)
      ⟨next, initial out metadataBase header.length⟩ ⟨ret, z⟩ ticks (encode [job]) := by
    simpa only [before, List.length_replicate, List.append_nil, job, hPayload] using hz
  have hIssue := hz'.rename_at 0 packetBank.injective hPlaced b hBox
  have hFrame (j : Fin r) (hj : ∀ i, bank i ≠ j) :
      (z.extend packetBank b).regs j = x.regs j := by
    have hPreserved : ∀ i, packetBank i ≠ j := fun i => hj (issuerBank i)
    rw [Data.extend_regs_of_forall_ne z b j hPreserved]
    exact Data.extend_regs_of_forall_ne a x j hj
  refine ⟨z.extend packetBank b, 21 + ticks, ?_, ?_, hZmem, hFrame⟩
  · change ticks ≤ 14 * header.length + (7 * w + 8) * scanned + 34 at hCost
    omega
  · simpa only [List.nil_append] using hWriter.seq hIssue

end Cslib.WordRAM.RegisterTrace.Jobs.LiteralPacket
