import Pi32v2

/-!
# Compare every scalar ASR encoding with LLVM

Run this file twice. In `asm` mode LLVM receives mnemonic operands.
In `bytes` mode Lean emits the same instructions as raw little-endian
halfwords. Comparing the resulting streams tests the entire encoding
space for this form, independently of how LLVM prints a disassembly.
-/

open Pi32v2

def main (args : List String) : IO Unit := do
  let binary ← match args with
    | ["asm"] => pure false
    | ["bytes"] => pure true
    | _ => throw (IO.userError "Expected asm or bytes")
  let out ← IO.getStdout

  -- Enumerating the fields gives 32 x 8 x 8 distinct operand triples.
  -- The first 64 instructions exercise the zero field, spelled 32 in
  -- assembly. Both streams visit in-place shifts as well as distinct registers.
  for imm in List.finRange 32 do
    for src in List.finRange 8 do
      for dst in List.finRange 8 do
        let i : Asr := ⟨dst, src, imm⟩
        if binary then
          let (lo, hi) := encode i
          out.write ⟨#[lo.toNat.toUInt8, hi.toNat.toUInt8]⟩
        else
          out.putStrLn s!"r{dst.val} = r{src.val} >>> {i.amount}"
