import Pi32v2

/-!
# Immediate arithmetic shifts observed on the FM-1

Julius Vitkauskas recorded these twelve `asr.rri` executions on an AC791N.
The rows below retain only the instruction bytes, decoded operands, source
and result words, and the low four processor status register (PSR) bits.

* [FM-1 captures, lines 439-450](https://github.com/jvitkauskas/pi32v2-isa/blob/252f224d3f35598d65120ec32558a6cc2166785e/hw/fm1-2026-10-24/results.jsonl#L439-L450)
* [Flag assignments](https://github.com/jvitkauskas/pi32v2-isa/blob/252f224d3f35598d65120ec32558a6cc2166785e/hw/report-p.md#L34-L40)
* [Source data under CC0-1.0](https://github.com/jvitkauskas/pi32v2-isa/blob/252f224d3f35598d65120ec32558a6cc2166785e/REUSE.toml#L9-L13)
-/

open Pi32v2

/-- Read PSR bits 3 through 0 as negative, zero, carry, and overflow. -/
private def flagsOf (psr : Nat) : Flags :=
  { n := psr.testBit 3, z := psr.testBit 2, c := psr.testBit 1, v := psr.testBit 0 }

/-- Each row gives the little-endian bytes, then `dst = src >>> amount`,
then the input word and PSR followed by the output word and PSR. -/
private def captured (lo hi : Byte) (dst src : Reg) (amount : Nat)
    (x : Word) (before : Nat) (y : Word) (after : Nat) : Bool :=
  match decode lo hi with
  | none => false
  | some i =>
    -- Only the source word and incoming flags affect this operation.
    -- Fill the other registers with a value distinct from every result
    -- so a missing write is visible even when the correct answer is zero.
    let initial : State := {
      reg := fun r => if r == src then x else 0x5a5a5a5a
      mem := fun _ => 0
      flags := flagsOf before
      pc := 0
    }

    -- Check the decoded fields as well as the observed effects. Different
    -- shifts can produce the same sign mask or zero for a given input.
    let out := exec i initial
    i.dest == dst && i.source == src && i.amount == amount && out.reg dst == y &&
      decide (out.flags = flagsOf after)

-- The zero count field means 32. These two in-place shifts distinguish
-- a full-width shift from a shift by zero and test sign extension.
example : captured 0x88 0xa0 0 0 32 0x55555555 3 0 5 := by decide +kernel
example : captured 0xff 0xbf 7 7 31 0x9d2fc2e3 5 0xffffffff 9 := by decide +kernel

-- Halving 127 yields 63 with carry set from the discarded bit. The
-- incoming overflow flag survives, while negative and zero clear.
example : captured 0x8b 0xa1 3 0 1 127 15 63 3 := by decide +kernel

-- The remaining captures vary the destination, count, sign, and carry.
example : captured 0x8a 0xbd 2 0 29 0xc0000000 13 0xfffffffe 9 := by decide +kernel
example : captured 0xca 0xae 2 4 14 255 14 0 4 := by decide +kernel
example : captured 0xcb 0xab 3 4 11 128 3 0 5 := by decide +kernel
example : captured 0xef 0xb3 7 6 19 0x4696ab9d 0 0x8d2 2 := by decide +kernel
example : captured 0xca 0xa2 2 4 2 0x51d0e600 1 0x14743980 1 := by decide +kernel
example : captured 0xbb 0xb3 3 3 19 0xdd9d6285 13 0xfffffbb3 11 := by decide +kernel
example : captured 0xaf 0xb7 7 2 23 0x7fc00000 3 255 3 := by decide +kernel
example : captured 0xbb 0xb7 3 3 23 255 2 0 4 := by decide +kernel
example : captured 0x8f 0xb0 7 0 16 0x9e21b7a3 7 0xffff9e21 11 := by decide +kernel
