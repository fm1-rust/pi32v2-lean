/-!
# A scalar instruction on the JieLi AC791N

At a halfword boundary, the bytes `8b a1` ask the CPU to halve the signed
word in r0 and put the result in r3. An arithmetic shift fills the vacated
bit with the sign, so -1 stays -1. The discarded bit becomes carry.

This model covers the 16-bit `asr.rri` form in isolation. See the
[encoding table](https://github.com/jvitkauskas/pi32v2-isa/blob/252f224d3f35598d65120ec32558a6cc2166785e/isa/pi32v2.toml#L3918-L3926)
and the [FM-1 flag observations](https://github.com/jvitkauskas/pi32v2-isa/blob/252f224d3f35598d65120ec32558a6cc2166785e/hw/report-p.md#L34-L40).
Unsupported encodings return `none`, which makes no prediction about
what the CPU does with them. The model assumes ordinary instruction
fetch outside parallel packets, hardware loops, and conditional blocks.
-/

namespace Pi32v2

abbrev Byte := BitVec 8
abbrev Word := BitVec 32
abbrev Reg := Fin 16

/-- Bits 3 through 0 of the processor status register, from high to low. -/
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- Visible state for this fragment. The PC counts bytes. Memory is a
stable byte map, with instruction fetches and no device side effects. -/
structure State where
  reg : Reg → Word
  mem : Word → Byte
  flags : Flags
  pc : Word

/-- Three bits select each low register. Keep the five encoded count bits
so every possible field, including zero, has a unique representation. -/
structure Asr where
  dst : Fin 8
  src : Fin 8
  imm : Fin 32
  deriving DecidableEq, Repr

def Asr.source (i : Asr) : Reg := i.src.castLE (by decide)
def Asr.dest (i : Asr) : Reg := i.dst.castLE (by decide)

/-- The zero field selects a full word of sign fill. Keep the effective
count as a natural number so that 32 cannot wrap back to zero. -/
def Asr.amount (i : Asr) : Nat :=
  if i.imm.val = 0 then 32 else i.imm.val

theorem Asr.amount_bounds (i : Asr) : 1 ≤ i.amount ∧ i.amount ≤ 32 := by
  unfold amount
  split <;> omega

/-- Encode the halfword `101nnnnn 1sss1ddd` in little-endian byte order.
The two fixed ones in the low byte contribute 128 + 8. The high byte
starts at 5 x 32 because the top three bits encode 5. -/
def encode (i : Asr) : Byte × Byte :=
  (BitVec.ofNat 8 (136 + 16 * i.src.val + i.dst.val),
   BitVec.ofNat 8 (160 + i.imm.val))

/-- Test the fixed bits before extracting either register. Bit 7 selects
the upper half of the byte and bit 3 the upper half of its low nibble.
Removing these bits leaves exactly three bits per register. -/
def decode (lo hi : Byte) : Option Asr :=
  if lo.toNat ≥ 128 ∧ lo.toNat % 16 ≥ 8 ∧ hi.toNat / 32 = 5 then
    some ⟨⟨lo.toNat % 8, by omega⟩, ⟨lo.toNat / 16 % 8, by omega⟩,
          ⟨hi.toNat % 32, by omega⟩⟩
  else none

/-- One scalar ASR. All operands come from the incoming state, including
the carry source when the destination overwrites the source register. -/
def exec (i : Asr) (s : State) : State :=
  -- The last bit shifted out is bit n - 1 of the original word. At the
  -- maximum shift this is bit 31, the sign bit itself.
  let x := s.reg i.source
  let y := x.sshiftRight i.amount

  -- N and Z describe the result. C remembers the discarded bit and V
  -- survives. A 16-bit instruction consumes two bytes of code.
  { s with
    reg := fun r => if r = i.dest then y else s.reg r
    flags := { s.flags with n := y.msb, z := y == 0, c := x.getLsbD (i.amount - 1) }
    pc := s.pc + 2 }

/-- Fetch the low byte first. The caller must identify an instruction
boundary. Even alignment alone cannot distinguish a continuation word. -/
def step (s : State) : Option State := do
  guard (s.pc.toNat % 2 = 0)
  let i ← decode (s.mem s.pc) (s.mem (s.pc + 1))
  return exec i s

end Pi32v2
