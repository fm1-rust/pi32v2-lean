import Tests.Captures
import Pi32v2.Half

/-!
# Decoder and fetch boundaries

Changing either fixed bit in the low byte or the three-bit tag in the
high byte must not silently select another scalar arithmetic shift.
-/

open Pi32v2

example : decode 0x0b 0xa1 = none := by decide
example : decode 0x83 0xa1 = none := by decide
example : decode 0x8b 0x81 = none := by decide
example : decode 0xa1 0x8b = none := by decide

-- A non-aligned fetch is outside the model even if the bytes match.
example (s : State) (odd : s.pc.toNat % 2 = 1) : step s = none := by
  simp [step, guard, odd]

-- A one-bit in-place shift must take carry from the old word.
-- For 1 the new word is zero, yet its discarded bit is set.
example (s : State) (one : s.reg 0 = 1) :
    (exec ⟨0, 0, 1⟩ s).flags.c = true := by
  change (s.reg 0).getLsbD 0 = true
  rw [one]
  rfl
